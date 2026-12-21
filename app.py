import os
import re
import calendar
import json
import base64
import sqlite3
import logging
import smtplib
import mimetypes
from email.mime.multipart import MIMEMultipart
from email.mime.text import MIMEText
from email.mime.base import MIMEBase
from email import encoders
from pathlib import Path
from datetime import datetime, date, timedelta, timezone
from zoneinfo import ZoneInfo
from functools import wraps

import requests
import stripe
import anthropic
from fpdf import FPDF
from requests.auth import HTTPBasicAuth
from flask import (
    Flask, g, render_template, request, redirect, url_for, flash, session, send_file,
    send_from_directory, Response, has_request_context
)
from werkzeug.security import generate_password_hash, check_password_hash
from apscheduler.schedulers.background import BackgroundScheduler

import gmail_poller
import fax_poller
import referral_email_poller

BASE_DIR = Path(__file__).resolve().parent
DATA_DIR = Path(os.environ.get('STORAGE_DIR', BASE_DIR)) / 'data'
DATA_DIR.mkdir(parents=True, exist_ok=True)
DB_PATH = DATA_DIR / 'callback_manager.db'
DOCS_DIR = DATA_DIR / 'documents'
DOCS_DIR.mkdir(parents=True, exist_ok=True)
REFERRAL_DIR = DATA_DIR / 'referral_attachments'
REFERRAL_DIR.mkdir(parents=True, exist_ok=True)
FAX_DIR = DATA_DIR / 'faxes'
FAX_DIR.mkdir(parents=True, exist_ok=True)

HOSPITALS = ['Dee Why Endoscopy', 'Mater Hospital', 'East Sydney Private Hospital']
DOC_TYPES = [
    ('colonoscopy_prep', 'Colonoscopy Prep'),
    ('gastroscopy_prep', 'Gastroscopy Prep'),
    ('ifc', 'Informed Consent Form (IFC)'),
]

# Standalone documents that aren't tied to a hospital's procedure paperwork -
# just the two consult/clinic room info sheets used for the welcome email.
EXTRA_DOCS = [
    ('nbh_consult_room_info', 'NBH Consultation Room Info'),
    ('mater_clinic_room_info', 'Mater Clinic Room Info'),
]


def _hospital_slug(name):
    return re.sub(r'[^a-z0-9]+', '_', name.lower()).strip('_')


def _to_e164(number):
    """Convert an Australian number to E.164 (+61...)."""
    digits = ''.join(filter(str.isdigit, str(number)))
    if digits.startswith('61'):
        return '+' + digits
    if digits.startswith('0'):
        return '+61' + digits[1:]
    if len(digits) == 9:
        return '+61' + digits
    return '+' + digits


def _log_sms(to_number, from_tag, body, status, error=None, purpose=None, task_id=None,
             provider_id=None, provider_status=None, price=None, raw=None):
    """Record one SMS attempt. Uses the request's own connection and commits
    straight away so the record survives even if the caller bails out."""
    try:
        db = get_db()
        db.execute(
            'INSERT INTO sms_log (created_at, to_number, from_tag, body, status, error, purpose, task_id, '
            'sent_by_id, provider_message_id, provider_status, price, raw_response) '
            'VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)',
            (datetime.now(timezone.utc).isoformat(), to_number, from_tag, body, status, error, purpose,
             task_id, session.get('user_id') if has_request_context() else None, provider_id,
             provider_status, price, (raw or '')[:3000] or None),
        )
        db.commit()
    except Exception:
        logger.exception('Could not write SMS log')


def _send_sms(to_number, message, alpha_tag=None, purpose=None, task_id=None):
    """Send via ClickSend (same API/pattern as review_sender). Returns None on
    success, or an error message string on failure. Pass alpha_tag to override
    the default sender name (e.g. a patient-facing tag vs. the staff one).

    ClickSend answers HTTP 200 / response_code SUCCESS for any request it
    could parse - even when it then refuses to send the message (no credit,
    bad number, unapproved sender). The real outcome is the per-message
    status, so that is what decides success here. Every attempt is logged
    to sms_log either way."""
    username = cfg('clicksend_username')
    api_key = cfg('clicksend_api_key')
    alpha_tag = alpha_tag or cfg('sms_alpha_tag') or 'CallbackMgr'
    to_e164 = _to_e164(to_number)
    if not username or not api_key:
        error = 'ClickSend is not set up yet — configure it under Settings first.'
        _log_sms(to_e164, alpha_tag, message, 'failed', error, purpose, task_id)
        return error

    payload = {'messages': [{
        'source': 'sdk',
        'from': alpha_tag,
        'body': message,
        'to': to_e164,
    }]}
    raw_text = ''
    try:
        resp = requests.post(
            'https://rest.clicksend.com/v3/sms/send',
            json=payload,
            auth=HTTPBasicAuth(username, api_key),
            timeout=15,
        )
        raw_text = resp.text
        result = resp.json()
    except Exception as e:
        logger.exception('SMS send failed')
        _log_sms(to_e164, alpha_tag, message, 'failed', str(e), purpose, task_id, raw=raw_text)
        return str(e)

    msgs = ((result.get('data') or {}).get('messages')) or []
    first = msgs[0] if msgs else {}
    provider_status = first.get('status')
    provider_id = first.get('message_id')
    price = first.get('message_price')
    error = None
    if result.get('response_code') != 'SUCCESS':
        error = result.get('response_msg') or str(result)
    elif not msgs:
        error = 'ClickSend did not confirm the message was queued.'
    elif str(provider_status or '').upper() != 'SUCCESS':
        error = f"ClickSend did not send it: {provider_status or 'unknown status'}"
        if 'CREDIT' in str(provider_status).upper():
            error += ' - the ClickSend account is out of credit.'
    _log_sms(to_e164, alpha_tag, message, 'failed' if error else 'sent', error, purpose, task_id,
             provider_id, provider_status, price, raw_text)
    return error


# Gmail rejects messages over 25 MB, and attachments grow by about a third
# once encoded for email - so this is the real ceiling on the files themselves.
MAX_ATTACH_BYTES = 18 * 1024 * 1024


def _uploaded_attachments(field='files'):
    """Files picked from the user's own computer, as (bytes, filename) pairs.
    They are only held for this send - nothing is saved on the server."""
    out = []
    for f in request.files.getlist(field):
        name = re.sub(r'[\x00-\x1f"]', '', (f.filename or '').replace('\\', '/').split('/')[-1]).strip()
        if name:
            out.append((f.read(), name))
    return out


def _send_email(to_addr, subject, body, attachments=None):
    """Send via the practice's Gmail (SMTP, same app-password used for reading
    Solium mail). attachments is a list of (path or bytes, filename) pairs.
    Returns None on success, or an error message string on failure."""
    gmail_address = cfg('gmail_address')
    gmail_password = cfg('gmail_app_password')
    if not gmail_address or not gmail_password:
        return 'Gmail is not set up yet — configure it under Settings first.'

    msg = MIMEMultipart()
    msg['From'] = gmail_address
    msg['To'] = to_addr
    msg['Subject'] = subject
    msg.attach(MIMEText(body, 'plain'))

    total = 0
    for source, attachment_name in (attachments or []):
        data = source if isinstance(source, bytes) else Path(source).read_bytes()
        total += len(data)
        if total > MAX_ATTACH_BYTES:
            return (f'The attachments are too big to email (limit {MAX_ATTACH_BYTES // (1024 * 1024)} MB in total). '
                    'Remove some, or send them in two emails.')
        ctype = mimetypes.guess_type(attachment_name)[0] or 'application/octet-stream'
        part = MIMEBase(*ctype.split('/', 1))
        part.set_payload(data)
        encoders.encode_base64(part)
        part.add_header('Content-Disposition', 'attachment', filename=attachment_name)
        msg.attach(part)

    try:
        with smtplib.SMTP_SSL('smtp.gmail.com', 465, timeout=120 if total > 1024 * 1024 else 30) as smtp:
            smtp.login(gmail_address, gmail_password)
            smtp.send_message(msg)
    except Exception as e:
        logger.exception('Email send failed')
        return str(e)
    return None

logging.basicConfig(
    level=logging.INFO,
    format='%(asctime)s %(levelname)s %(message)s',
    handlers=[
        logging.StreamHandler(),  # so Railway's log viewer actually shows this
        logging.FileHandler(str(BASE_DIR / 'error.log')),
    ],
)
logger = logging.getLogger('callback_manager')

app = Flask(__name__)
app.secret_key = os.environ.get('SECRET_KEY', 'dev-secret-change-me')
app.config['TEMPLATES_AUTO_RELOAD'] = True

OUTCOME_LABELS = {
    'completed': 'Completed',
    'deleted': 'Deleted',
    'message_for_doctor': 'Forward to Dr Tu',  # legacy label, for archived tasks from before this changed
}

SCHEMA = """
CREATE TABLE IF NOT EXISTS users (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    display_name TEXT NOT NULL,
    role TEXT NOT NULL DEFAULT 'actioneer',
    rate_per_task REAL,
    token_rate REAL,
    hourly_rate REAL,
    clinic_hourly_rate REAL,
    office_hourly_rate REAL,
    abn TEXT,
    phone_number TEXT,
    is_doctor INTEGER NOT NULL DEFAULT 0,
    active INTEGER NOT NULL DEFAULT 1
);

CREATE TABLE IF NOT EXISTS tasks (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    created_at TEXT NOT NULL,
    patient_name TEXT,
    phone_number TEXT,
    message_text TEXT,
    source_label TEXT,
    attachment_filename TEXT,
    intake_source TEXT,
    intake_kind TEXT,
    urgency TEXT,
    gmail_message_id TEXT UNIQUE,
    status TEXT NOT NULL DEFAULT 'open',
    claimed_by_id INTEGER,
    claimed_at TEXT,
    outcome_type TEXT,
    outcome_note TEXT,
    actioned_by_id INTEGER,
    actioned_at TEXT,
    pay_amount REAL,
    payroll_run_id INTEGER,
    doctor_handled_at TEXT,
    doctor_handled_by_id INTEGER,
    pending_question_for INTEGER,
    referral_ack_sms_sent_at TEXT
);

CREATE TABLE IF NOT EXISTS task_notes (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    task_id INTEGER NOT NULL,
    author_id INTEGER,
    created_at TEXT NOT NULL,
    note TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS config (
    key TEXT PRIMARY KEY,
    value TEXT
);

CREATE TABLE IF NOT EXISTS payroll_runs (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    user_id INTEGER NOT NULL,
    period_start TEXT,
    period_end TEXT,
    total_amount REAL,
    paid_at TEXT,
    pay_date TEXT,
    employer_name TEXT,
    employer_abn TEXT,
    worker_abn TEXT
);

CREATE TABLE IF NOT EXISTS payments (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    task_id INTEGER,
    user_id INTEGER NOT NULL,
    amount REAL NOT NULL,
    minutes REAL,
    reason TEXT NOT NULL,
    created_at TEXT NOT NULL,
    payroll_run_id INTEGER
);

CREATE TABLE IF NOT EXISTS sms_log (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    created_at TEXT NOT NULL,
    to_number TEXT,
    from_tag TEXT,
    body TEXT,
    status TEXT NOT NULL,
    error TEXT,
    purpose TEXT,
    task_id INTEGER,
    sent_by_id INTEGER,
    provider_message_id TEXT,
    provider_status TEXT,
    price REAL,
    raw_response TEXT,
    acknowledged INTEGER NOT NULL DEFAULT 0
);

CREATE TABLE IF NOT EXISTS clinic_sessions (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    user_id INTEGER NOT NULL,
    start_at TEXT NOT NULL,
    end_at TEXT,
    started_by_id INTEGER,
    ended_by_id INTEGER,
    payment_id INTEGER
);

CREATE TABLE IF NOT EXISTS messages (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    author_id INTEGER,
    recipient_id INTEGER,
    created_at TEXT NOT NULL,
    body TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS email_templates (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    name TEXT NOT NULL,
    subject TEXT NOT NULL,
    body TEXT NOT NULL,
    created_at TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS fax_documents (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    received_at TEXT NOT NULL,
    from_number TEXT,
    pdf_filename TEXT NOT NULL,
    gmail_message_id TEXT UNIQUE,
    category TEXT,
    patient_name TEXT,
    notes TEXT,
    filed_by_id INTEGER,
    filed_at TEXT,
    linked_task_id INTEGER,
    ai_category TEXT,
    ai_patient_name TEXT,
    ai_suggested_action TEXT,
    ai_reasoning TEXT,
    ai_analyzed_at TEXT,
    source TEXT NOT NULL DEFAULT 'fax',
    from_address TEXT,
    subject TEXT,
    dismissed_at TEXT
);

CREATE TABLE IF NOT EXISTS paid_questions (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    created_at TEXT NOT NULL,
    patient_name TEXT NOT NULL,
    patient_mobile TEXT NOT NULL,
    patient_email TEXT NOT NULL,
    clinic_seen TEXT NOT NULL,
    request_type TEXT NOT NULL,
    question_text TEXT NOT NULL,
    amount_cents INTEGER NOT NULL,
    stripe_checkout_session_id TEXT,
    stripe_payment_intent_id TEXT,
    status TEXT NOT NULL DEFAULT 'awaiting_payment',
    answer_text TEXT,
    decided_by_id INTEGER,
    decided_at TEXT,
    linked_task_id INTEGER
);
"""


def get_db():
    db = getattr(g, '_database', None)
    if db is None:
        db = g._database = sqlite3.connect(str(DB_PATH))
        db.row_factory = sqlite3.Row
        db.execute('PRAGMA foreign_keys = ON')
    return db


@app.teardown_appcontext
def close_db(exception):
    db = getattr(g, '_database', None)
    if db is not None:
        db.close()


def _migrate(db):
    """Add columns introduced after tasks/users already existed in the wild."""
    existing_task_cols = {row['name'] for row in db.execute('PRAGMA table_info(tasks)').fetchall()}
    for col, decl in [('doctor_handled_at', 'TEXT'), ('doctor_handled_by_id', 'INTEGER'),
                       ('pending_question_for', 'INTEGER'), ('attachment_filename', 'TEXT'),
                       ('intake_source', 'TEXT'), ('intake_kind', 'TEXT'), ('urgency', 'TEXT'),
                       ('referral_ack_sms_sent_at', 'TEXT')]:
        if col not in existing_task_cols:
            db.execute(f'ALTER TABLE tasks ADD COLUMN {col} {decl}')

    existing_user_cols = {row['name'] for row in db.execute('PRAGMA table_info(users)').fetchall()}
    if 'token_rate' not in existing_user_cols:
        db.execute('ALTER TABLE users ADD COLUMN token_rate REAL')
    if 'is_doctor' not in existing_user_cols:
        db.execute('ALTER TABLE users ADD COLUMN is_doctor INTEGER NOT NULL DEFAULT 0')
    if 'hourly_rate' not in existing_user_cols:
        db.execute('ALTER TABLE users ADD COLUMN hourly_rate REAL')
    if 'clinic_hourly_rate' not in existing_user_cols:
        db.execute('ALTER TABLE users ADD COLUMN clinic_hourly_rate REAL')
    if 'office_hourly_rate' not in existing_user_cols:
        db.execute('ALTER TABLE users ADD COLUMN office_hourly_rate REAL')
    if 'abn' not in existing_user_cols:
        db.execute('ALTER TABLE users ADD COLUMN abn TEXT')

    existing_run_cols = {row['name'] for row in db.execute('PRAGMA table_info(payroll_runs)').fetchall()}
    for col in ('pay_date', 'employer_name', 'employer_abn', 'worker_abn'):
        if col not in existing_run_cols:
            db.execute(f'ALTER TABLE payroll_runs ADD COLUMN {col} TEXT')
    if 'phone_number' not in existing_user_cols:
        db.execute('ALTER TABLE users ADD COLUMN phone_number TEXT')

    existing_payment_cols = {row['name'] for row in db.execute('PRAGMA table_info(payments)').fetchall()}
    if 'minutes' not in existing_payment_cols:
        db.execute('ALTER TABLE payments ADD COLUMN minutes REAL')

    existing_message_cols = {row['name'] for row in db.execute('PRAGMA table_info(messages)').fetchall()}
    if 'recipient_id' not in existing_message_cols:
        db.execute('ALTER TABLE messages ADD COLUMN recipient_id INTEGER')

    existing_fax_cols = {row['name'] for row in db.execute('PRAGMA table_info(fax_documents)').fetchall()}
    for col, decl in [('ai_category', 'TEXT'), ('ai_patient_name', 'TEXT'),
                       ('ai_suggested_action', 'TEXT'), ('ai_reasoning', 'TEXT'),
                       ('ai_analyzed_at', 'TEXT'), ('from_address', 'TEXT'), ('subject', 'TEXT'),
                       ('dismissed_at', 'TEXT')]:
        if col not in existing_fax_cols:
            db.execute(f'ALTER TABLE fax_documents ADD COLUMN {col} {decl}')
    if 'source' not in existing_fax_cols:
        db.execute("ALTER TABLE fax_documents ADD COLUMN source TEXT NOT NULL DEFAULT 'fax'")

    # task_id used to be required - relax it so clinic/phone time can be logged
    # without being tied to a specific callback task. SQLite can't drop a NOT
    # NULL constraint in place, so rebuild the table.
    task_id_notnull = next(
        (row['notnull'] for row in db.execute('PRAGMA table_info(payments)').fetchall()
         if row['name'] == 'task_id'),
        0,
    )
    if task_id_notnull:
        db.execute('''
            CREATE TABLE payments_new (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                task_id INTEGER,
                user_id INTEGER NOT NULL,
                amount REAL NOT NULL,
                minutes REAL,
                reason TEXT NOT NULL,
                created_at TEXT NOT NULL,
                payroll_run_id INTEGER
            )
        ''')
        db.execute(
            'INSERT INTO payments_new (id, task_id, user_id, amount, minutes, reason, created_at, payroll_run_id) '
            'SELECT id, task_id, user_id, amount, minutes, reason, created_at, payroll_run_id FROM payments'
        )
        db.execute('DROP TABLE payments')
        db.execute('ALTER TABLE payments_new RENAME TO payments')

    # Warren predates the 'delegate' role - promote him if he's still 'actioneer'.
    db.execute("UPDATE users SET role = 'delegate' WHERE display_name = 'Warren' AND role = 'actioneer'")
    # Pay moved from per-task rates to an hourly rate - give Warren a default
    # if he doesn't have one yet (old per-task fields are no longer used).
    db.execute("UPDATE users SET hourly_rate = 30.0 WHERE display_name = 'Warren' AND hourly_rate IS NULL")
    db.execute("UPDATE users SET clinic_hourly_rate = 33.0 WHERE display_name = 'Warren' AND clinic_hourly_rate IS NULL")
    db.execute("UPDATE users SET office_hourly_rate = 40.0 WHERE display_name = 'Warren' AND office_hourly_rate IS NULL")
    # Sally and Dr Tu should have the same interface - both full admins.
    db.execute("UPDATE users SET role = 'admin' WHERE display_name = 'Sally' AND role = 'actioneer'")
    # 'Forward to Dr Tu' needs to know which admin is actually the doctor.
    db.execute("UPDATE users SET is_doctor = 1 WHERE display_name = 'Dr Jeffrey Tu'")

    # Rosie - second delegate alongside Warren, same access and starting
    # rates (adjustable later under Users/Payroll). Uses the existing shared
    # login password - no new credential involved.
    if not db.execute("SELECT id FROM users WHERE display_name = 'Rosie'").fetchone():
        db.execute(
            "INSERT INTO users (display_name, role, hourly_rate, clinic_hourly_rate, office_hourly_rate, active) "
            "VALUES ('Rosie', 'delegate', 33.0, 33.0, 40.0, 1)"
        )

    # One-time: consolidated the separate $30/hr phone-task rate into the
    # $33/hr off-office rate - one number for anything that isn't in-office,
    # plus $40/hr for office time. Fixes anyone still on the old $30 tier,
    # and recalculates any not-yet-paid amounts that were logged at that old
    # rate so payroll reflects the corrected $33 uniformly. Already-paid
    # history is left untouched. Gated so a future hire can still
    # legitimately be set to exactly $30/hr without this silently undoing it.
    if not db.execute("SELECT value FROM config WHERE key = 'phone_rate_consolidated_v1'").fetchone():
        db.execute("UPDATE users SET hourly_rate = 33.0 WHERE hourly_rate = 30.0")
        db.execute(
            "UPDATE payments SET amount = ROUND(minutes / 60.0 * 33.0, 2) "
            "WHERE payroll_run_id IS NULL AND reason IN ('time', 'phone_time') AND minutes IS NOT NULL"
        )
        db.execute(
            "INSERT INTO config (key, value) VALUES ('phone_rate_consolidated_v1', '1') "
            "ON CONFLICT(key) DO UPDATE SET value = excluded.value"
        )

    # Deleted tasks used to vanish (status 'deleted'); they now live in the
    # Archive like everything else that has come through, marked Deleted.
    db.execute(
        "UPDATE tasks SET status = 'done', outcome_type = 'deleted', "
        "outcome_note = COALESCE(outcome_note, 'Deleted from the queue.'), "
        "actioned_at = COALESCE(actioned_at, ?) WHERE status = 'deleted'",
        (datetime.now(timezone.utc).isoformat(),),
    )
    db.commit()


def init_db():
    db = sqlite3.connect(str(DB_PATH))
    db.row_factory = sqlite3.Row
    db.executescript(SCHEMA)
    db.commit()
    _migrate(db)

    existing = db.execute('SELECT COUNT(*) AS n FROM users').fetchone()['n']
    if existing == 0:
        seed = [
            ('Dr Jeffrey Tu', 'admin', None, None, None, 1),
            ('Sally', 'admin', None, None, None, 0),
            ('Warren', 'delegate', 30.0, 33.0, 40.0, 0),
        ]
        for display_name, role, hourly_rate, clinic_hourly_rate, office_hourly_rate, is_doctor in seed:
            db.execute(
                'INSERT INTO users (display_name, role, hourly_rate, clinic_hourly_rate, office_hourly_rate, is_doctor) '
                'VALUES (?, ?, ?, ?, ?, ?)',
                (display_name, role, hourly_rate, clinic_hourly_rate, office_hourly_rate, is_doctor),
            )
        db.commit()
    db.close()


def cfg(key, default=None):
    row = get_db().execute('SELECT value FROM config WHERE key = ?', (key,)).fetchone()
    return row['value'] if row else default


def set_cfg(key, value):
    db = get_db()
    db.execute(
        'INSERT INTO config (key, value) VALUES (?, ?) '
        'ON CONFLICT(key) DO UPDATE SET value = excluded.value',
        (key, value),
    )
    db.commit()


def current_user():
    uid = session.get('user_id')
    if not uid:
        return None
    return get_db().execute('SELECT * FROM users WHERE id = ?', (uid,)).fetchone()


# 'admin'/'actioneer' see the full incoming queue and can assign work to a
# 'delegate' (Warren) - a delegate only ever sees tasks assigned to them.
FULL_ACCESS_ROLES = ('admin', 'actioneer')


def _can_manage_task(task):
    if session.get('role') in FULL_ACCESS_ROLES:
        return True
    return task['claimed_by_id'] == session.get('user_id')


def _parse_minutes(user, raw):
    """Returns (minutes_or_None, error_message_or_None). Required if the user
    is on an hourly rate, optional (and ignored) otherwise."""
    raw = (raw or '').strip()
    if not raw:
        if user['hourly_rate']:
            return None, "Log how many minutes you spent - that's what you get paid on."
        return None, None
    try:
        return float(raw), None
    except ValueError:
        return None, 'Minutes needs to be a number.'


def _parse_iso(value):
    dt = datetime.fromisoformat(value)
    return dt if dt.tzinfo else dt.replace(tzinfo=timezone.utc)


def _clinic_overlap_minutes(db, user_id, minutes, end_dt):
    """How many of the `minutes` worked (ending at end_dt) fall inside one of
    this person's clinic sessions. Those minutes are already paid at the office
    rate, so they must not be paid again at the off-site rate."""
    start_dt = end_dt - timedelta(minutes=minutes)
    covered = 0.0
    for s in db.execute('SELECT start_at, end_at FROM clinic_sessions WHERE user_id = ?', (user_id,)).fetchall():
        s_start = _parse_iso(s['start_at'])
        s_end = _parse_iso(s['end_at']) if s['end_at'] else end_dt
        secs = (min(s_end, end_dt) - max(s_start, start_dt)).total_seconds()
        if secs > 0:
            covered += secs / 60.0
    return min(covered, minutes)


def _covered_message(covered, minutes):
    paid = minutes - covered
    if paid > 0.01:
        return (f'{covered:g} of those {minutes:g} min fell inside your clinic time (already paid at the '
                f'office rate), so only {paid:g} min is paid separately.')
    return f'All {minutes:g} min fell inside your clinic time (already paid at the office rate), so nothing extra is paid.'


def _log_time(db, task_id, user, minutes, now):
    """Record active minutes spent, paid at the user's hourly rate (locked in
    at the rate in effect right now, so later rate changes don't rewrite
    history). No-op if they're not on an hourly rate. Minutes that overlap a
    clinic session are not paid again (no double-dipping on office hours)."""
    if not minutes or not user['hourly_rate']:
        return
    covered = _clinic_overlap_minutes(db, user['id'], minutes, _parse_iso(now))
    if covered > 0.01:
        flash(_covered_message(covered, minutes), 'info')
    paid = minutes - covered
    if paid <= 0.01:
        return
    amount = round(paid / 60.0 * user['hourly_rate'], 2)
    db.execute(
        'INSERT INTO payments (task_id, user_id, amount, minutes, reason, created_at) '
        'VALUES (?, ?, ?, ?, ?, ?)',
        (task_id, user['id'], amount, paid, 'time', now),
    )


def _log_standalone_time(db, user, minutes, rate, reason, now):
    """Same idea as _log_time but not tied to a specific task - e.g. clinic
    time. rate is locked in at whatever's passed, same as _log_time. Off-site
    reasons skip any minutes covered by a clinic session; returns those
    covered minutes."""
    if not minutes or not rate:
        return 0.0
    covered = 0.0
    if reason in ('phone_time', 'clinic_time'):
        covered = _clinic_overlap_minutes(db, user['id'], minutes, _parse_iso(now))
    paid = minutes - covered
    if paid > 0.01:
        db.execute(
            'INSERT INTO payments (task_id, user_id, amount, minutes, reason, created_at) '
            'VALUES (?, ?, ?, ?, ?, ?)',
            (None, user['id'], round(paid / 60.0 * rate, 2), paid, reason, now),
        )
    return covered


# ---------- clinic sessions (office-rate time marked by Dr Tu / Sally) ----------

def _open_clinic_session(db, user_id):
    return db.execute(
        'SELECT * FROM clinic_sessions WHERE user_id = ? AND end_at IS NULL', (user_id,)
    ).fetchone()


def _close_clinic_session(db, sess, end_dt, by_id):
    """Ends a session and books the office-rate pay for its duration."""
    minutes = round(max((end_dt - _parse_iso(sess['start_at'])).total_seconds() / 60.0, 0), 2)
    user = db.execute('SELECT * FROM users WHERE id = ?', (sess['user_id'],)).fetchone()
    payment_id = None
    if minutes > 0 and user and user['office_hourly_rate']:
        cur = db.execute(
            'INSERT INTO payments (task_id, user_id, amount, minutes, reason, created_at) '
            'VALUES (?, ?, ?, ?, ?, ?)',
            (None, user['id'], round(minutes / 60.0 * user['office_hourly_rate'], 2), minutes,
             'office_time', end_dt.isoformat()),
        )
        payment_id = cur.lastrowid
    db.execute('UPDATE clinic_sessions SET end_at = ?, payment_id = ?, ended_by_id = ? WHERE id = ?',
               (end_dt.isoformat(), payment_id, by_id, sess['id']))
    return minutes


PAYROLL_ONLY_ENDPOINTS = ('payroll', 'payroll_export_pdf', 'payroll_slip', 'payroll_slip_run',
                          'payroll_slip_pdf', 'logout')


@app.before_request
def require_login():
    if request.endpoint is None or request.endpoint in (
        'login', 'static', 'service_worker', 'ask_form', 'ask_success', 'ask_webhook',
    ):
        return None
    if session.get('payroll_only'):
        if request.endpoint in PAYROLL_ONLY_ENDPOINTS:
            return None
        flash('This login only has access to Payroll.', 'warning')
        return redirect(url_for('payroll'))
    if not session.get('user_id'):
        return redirect(url_for('login', next=request.path))
    return None


@app.route('/sw.js')
def service_worker():
    # Served from the root (not /static/) so its scope covers the whole app,
    # not just /static/ - a service worker's default scope is its own directory.
    return send_from_directory(app.static_folder, 'sw.js', mimetype='application/javascript')


def admin_required(view):
    @wraps(view)
    def wrapped(*args, **kwargs):
        if session.get('role') != 'admin':
            flash('That page is admin-only.', 'warning')
            return redirect(url_for('queue'))
        return view(*args, **kwargs)
    return wrapped


def payroll_access_required(view):
    """Admin (Dr Tu/Sally) or the restricted Mediq Payroll login - anyone
    else gets bounced. Individual mutating actions inside the view (adjust
    an amount, delete an entry, change a pay rate) still check
    session.get('payroll_only') themselves and refuse those specifically -
    this decorator only gates getting into the page at all."""
    @wraps(view)
    def wrapped(*args, **kwargs):
        if session.get('payroll_only') or session.get('role') == 'admin':
            return view(*args, **kwargs)
        flash('That page is admin-only.', 'warning')
        return redirect(url_for('queue'))
    return wrapped


@app.context_processor
def inject_globals():
    user = current_user()
    all_users = []
    unfiled_fax_count = 0
    pending_paid_qa_count = 0
    sms_failed_recent = 0
    if user:
        all_users = get_db().execute(
            'SELECT id, display_name FROM users WHERE active = 1 ORDER BY display_name'
        ).fetchall()
        if user['role'] in FULL_ACCESS_ROLES:
            unfiled_fax_count = get_db().execute(
                "SELECT COUNT(*) AS n FROM fax_documents WHERE category IS NULL AND dismissed_at IS NULL"
            ).fetchone()['n']
            pending_paid_qa_count = get_db().execute(
                "SELECT COUNT(*) AS n FROM paid_questions WHERE status = 'pending_review'"
            ).fetchone()['n']
            sms_failed_recent = get_db().execute(
                "SELECT COUNT(*) AS n FROM sms_log WHERE status = 'failed' AND created_at >= ? "
                "AND COALESCE(acknowledged, 0) = 0",
                ((datetime.now(timezone.utc) - timedelta(days=14)).isoformat(),),
            ).fetchone()['n']
    return {
        'current_user': user,
        'outcome_labels': OUTCOME_LABELS,
        'all_users': all_users,
        'endoscopy_manager_url': cfg('endoscopy_manager_url', '') if user else '',
        'practice_manager_url': cfg('practice_manager_url', '') if user else '',
        'unfiled_fax_count': unfiled_fax_count,
        'pending_paid_qa_count': pending_paid_qa_count,
        'sms_failed_recent': sms_failed_recent,
    }


# ---------- auth ----------
# One shared password gets anyone past the door; a "who's acting" picker on
# login (and a quick switcher in the nav) is what attributes tasks to a
# specific person for the archive/payroll records.

@app.route('/login', methods=['GET', 'POST'])
def login():
    db = get_db()
    users = db.execute(
        'SELECT * FROM users WHERE active = 1 ORDER BY role, display_name'
    ).fetchall()
    first_run = not cfg('shared_password_hash')

    if request.method == 'POST':
        if first_run:
            password = request.form.get('password', '')
            confirm = request.form.get('password_confirm', '')
            if not password or password != confirm:
                flash('Passwords must match and not be empty.', 'danger')
            else:
                set_cfg('shared_password_hash', generate_password_hash(password))
                flash('Password set — log in below.', 'success')
            return redirect(url_for('login'))

        password = request.form.get('password', '')
        user_id = request.form.get('user_id', '')

        if user_id == 'payroll':
            payroll_hash = cfg('payroll_password_hash')
            if payroll_hash and check_password_hash(payroll_hash, password):
                session.clear()
                session['payroll_only'] = True
                return redirect(url_for('payroll'))
            flash('Incorrect password.', 'danger')
            return render_template('login.html', first_run=first_run, users=users,
                                    has_payroll_password=bool(cfg('payroll_password_hash')))

        user = db.execute('SELECT * FROM users WHERE id = ? AND active = 1', (user_id,)).fetchone()
        if user and check_password_hash(cfg('shared_password_hash'), password):
            session['user_id'] = user['id']
            session['role'] = user['role']
            session['display_name'] = user['display_name']
            return redirect(request.args.get('next') or url_for('queue'))
        flash('Incorrect password.', 'danger')

    return render_template('login.html', first_run=first_run, users=users,
                            has_payroll_password=bool(cfg('payroll_password_hash')))


@app.route('/logout')
def logout():
    session.clear()
    return redirect(url_for('login'))


@app.route('/switch-user', methods=['POST'])
def switch_user():
    user_id = request.form.get('user_id')
    user = get_db().execute('SELECT * FROM users WHERE id = ? AND active = 1', (user_id,)).fetchone()
    if user:
        session['user_id'] = user['id']
        session['role'] = user['role']
        session['display_name'] = user['display_name']
    return redirect(request.referrer or url_for('queue'))


# ---------- messages (general noticeboard, not tied to a task) ----------

@app.route('/messages', methods=['GET', 'POST'])
def messages_page():
    db = get_db()
    if request.method == 'POST':
        body = request.form.get('body', '').strip()
        recipient_id = request.form.get('recipient_id', '').strip() or None
        if recipient_id and not db.execute(
            'SELECT 1 FROM users WHERE id = ? AND active = 1', (recipient_id,)
        ).fetchone():
            recipient_id = None
        if body:
            db.execute(
                'INSERT INTO messages (author_id, recipient_id, created_at, body) VALUES (?, ?, ?, ?)',
                (session['user_id'], recipient_id, datetime.now(timezone.utc).isoformat(), body),
            )
            db.commit()
            flash('Message sent.' if recipient_id else 'Message posted.', 'success')
        return redirect(url_for('messages_page'))

    # Everyone sees public posts; direct messages are only visible to the
    # sender and the recipient - not a broadcast, so nobody else's DMs show up.
    rows = db.execute(
        "SELECT m.*, u.display_name AS author_name, r.display_name AS recipient_name FROM messages m "
        "LEFT JOIN users u ON u.id = m.author_id "
        "LEFT JOIN users r ON r.id = m.recipient_id "
        "WHERE m.recipient_id IS NULL OR m.recipient_id = ? OR m.author_id = ? "
        "ORDER BY m.created_at DESC LIMIT 200",
        (session['user_id'], session['user_id']),
    ).fetchall()
    recipients = db.execute(
        "SELECT id, display_name FROM users WHERE active = 1 AND id != ? ORDER BY display_name",
        (session['user_id'],),
    ).fetchall()
    return render_template('messages.html', messages=rows, recipients=recipients)


@app.route('/messages/<int:message_id>/delete', methods=['POST'])
def delete_message(message_id):
    db = get_db()
    message = db.execute('SELECT * FROM messages WHERE id = ?', (message_id,)).fetchone()
    if not message:
        flash('Message not found.', 'warning')
        return redirect(url_for('messages_page'))
    uid = session.get('user_id')
    if (session.get('role') not in FULL_ACCESS_ROLES
            and message['author_id'] != uid and message['recipient_id'] != uid):
        flash('You can only delete your own messages.', 'warning')
        return redirect(url_for('messages_page'))
    db.execute('DELETE FROM messages WHERE id = ?', (message_id,))
    db.commit()
    flash('Message deleted.', 'success')
    return redirect(url_for('messages_page'))


# ---------- document library (prep sheets + IFC per hospital) ----------

@app.route('/documents')
def documents_page():
    grid = []
    for hosp in HOSPITALS:
        slug = _hospital_slug(hosp)
        docs = []
        for key, label in DOC_TYPES:
            docs.append({
                'key': key,
                'label': label,
                'exists': (DOCS_DIR / slug / f'{key}.pdf').exists(),
            })
        grid.append({'hospital': hosp, 'slug': slug, 'docs': docs})
    extra = [
        {'key': key, 'label': label, 'exists': (DOCS_DIR / f'{key}.pdf').exists()}
        for key, label in EXTRA_DOCS
    ]
    return render_template(
        'documents.html', grid=grid, doc_types=DOC_TYPES, extra=extra,
        can_upload=session.get('role') in FULL_ACCESS_ROLES,
    )


@app.route('/documents/upload', methods=['POST'])
def upload_document():
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can upload documents.', 'warning')
        return redirect(url_for('documents_page'))
    hospital = request.form.get('hospital', '')
    doc_key = request.form.get('doc_key', '')
    valid_keys = {k for k, _ in DOC_TYPES}
    f = request.files.get('file')
    if hospital not in HOSPITALS or doc_key not in valid_keys or not f or not f.filename:
        flash('Choose a hospital, document type, and PDF file.', 'warning')
        return redirect(url_for('documents_page'))
    folder = DOCS_DIR / _hospital_slug(hospital)
    folder.mkdir(parents=True, exist_ok=True)
    f.save(str(folder / f'{doc_key}.pdf'))
    flash(f'Uploaded {dict(DOC_TYPES).get(doc_key, doc_key)} for {hospital}.', 'success')
    return redirect(url_for('documents_page'))


@app.route('/documents/upload-extra', methods=['POST'])
def upload_extra_document():
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can upload documents.', 'warning')
        return redirect(url_for('documents_page'))
    doc_key = request.form.get('doc_key', '')
    valid_keys = {k for k, _ in EXTRA_DOCS}
    f = request.files.get('file')
    if doc_key not in valid_keys or not f or not f.filename:
        flash('Choose a document type and PDF file.', 'warning')
        return redirect(url_for('documents_page'))
    f.save(str(DOCS_DIR / f'{doc_key}.pdf'))
    flash(f'Uploaded {dict(EXTRA_DOCS).get(doc_key, doc_key)}.', 'success')
    return redirect(url_for('documents_page'))


# ---------- booking checklist (quick reference for new-patient calls) ----------

@app.route('/checklist')
def checklist_page():
    return render_template('checklist.html')


# ---------- stats (counts by how a task came in) ----------

STAT_CATEGORIES = [
    ('halaxy_new', 'Halaxy new bookings'),
    ('ai_new', 'AI (Solium) new bookings'),
    ('referral_drop', 'Referral drops'),
    ('fax_email_referral', 'Fax / email referrals'),
    ('solium_callback', 'Callback requests'),
    ('halaxy_followup', 'Halaxy follow-ups'),
    ('solium_followup', 'AI follow-ups'),
    ('other', 'Other / manual'),
]
STAT_LABELS = dict(STAT_CATEGORIES)
NEW_PATIENT_KEYS = ('halaxy_new', 'ai_new', 'referral_drop')


def _stat_category(source, kind, label):
    if source == 'halaxy' and kind == 'appointment_new':
        return 'halaxy_new'
    if source == 'solium' and kind == 'appointment_new':
        return 'ai_new'
    if source == 'solium' and kind == 'callback_request':
        return 'solium_callback'
    if source == 'halaxy' and kind == 'appointment_followup':
        return 'halaxy_followup'
    if source == 'solium' and kind == 'appointment_followup':
        return 'solium_followup'
    if (label or '').strip().lower() == 'referral drop':
        return 'referral_drop'
    if (label or '') in ('Fax referral', 'Email referral'):
        return 'fax_email_referral'
    return 'other'


def _pct_change(now, before):
    """Percent change, or None when there's nothing to compare against."""
    if not before:
        return None
    return (now - before) / before * 100.0


def _build_stats(rows, today, include_fax=False):
    """Month-by-month task counts (months are Sydney calendar months), plus a
    fair mid-month comparison: this month so far vs the same days last month,
    and this month projected to the end vs last month's full total."""
    new_keys = NEW_PATIENT_KEYS + (('fax_email_referral',) if include_fax else ())
    months = {}
    for r in rows:
        day = _local_date(r['created_at'])
        cat = _stat_category(r['intake_source'], r['intake_kind'], r['source_label'])
        m = months.setdefault((day.year, day.month), {'cat': {}, 'daily': {}})
        m['cat'][cat] = m['cat'].get(cat, 0) + 1
        by_day = m['daily'].setdefault(cat, {})
        by_day[day.day] = by_day.get(day.day, 0) + 1

    cur_key = (today.year, today.month)
    prev_key = (today.year - 1, 12) if today.month == 1 else (today.year, today.month - 1)
    months.setdefault(cur_key, {'cat': {}, 'daily': {}})

    def total_new(cat_counts):
        return sum(cat_counts.get(k, 0) for k in new_keys)

    month_rows = []
    ordered = sorted(months, reverse=True)
    for key in ordered:
        m = months[key]
        days_in_month = calendar.monthrange(*key)[1]
        is_current = key == cur_key
        elapsed = today.day if is_current else days_in_month
        new_total = total_new(m['cat'])
        projected = new_total / elapsed * days_in_month if is_current and elapsed else None
        month_rows.append({
            'key': key,
            'label': f'{calendar.month_name[key[1]]} {key[0]}',
            'is_current': is_current,
            'elapsed': elapsed,
            'days_in_month': days_in_month,
            'counts': m['cat'],
            'new_total': new_total,
            'all_total': sum(m['cat'].values()),
            'projected_new': projected,
        })
    # change vs the month before, for finished months only
    by_key = {r['key']: r for r in month_rows}
    for r in month_rows:
        prev = by_key.get((r['key'][0] - 1, 12) if r['key'][1] == 1 else (r['key'][0], r['key'][1] - 1))
        r['change'] = None if r['is_current'] or not prev else _pct_change(r['new_total'], prev['new_total'])

    max_bar = max([r['projected_new'] if r['projected_new'] is not None else r['new_total'] for r in month_rows] + [1])
    for r in month_rows:
        shown = max(r['projected_new'] or 0, r['new_total'])
        r['bar_actual'] = r['new_total'] / max_bar * 100
        r['bar_projected'] = max(shown - r['new_total'], 0) / max_bar * 100

    # --- this month vs last month, like for like
    cur, prev = months[cur_key], months.get(prev_key, {'cat': {}, 'daily': {}})
    n = today.day
    days_cur = calendar.monthrange(*cur_key)[1]
    days_prev = calendar.monthrange(*prev_key)[1]

    def upto(m, cat, last_day):
        return sum(c for d, c in m['daily'].get(cat, {}).items() if d <= last_day)

    comparison = []
    for cat in list(new_keys) + ['__total__']:
        keys = new_keys if cat == '__total__' else (cat,)
        now_so_far = sum(upto(cur, k, n) for k in keys)
        last_same = sum(upto(prev, k, min(n, days_prev)) for k in keys)
        last_full = sum(prev['cat'].get(k, 0) for k in keys)
        projected = now_so_far / n * days_cur
        comparison.append({
            'label': 'Total new patients' if cat == '__total__' else STAT_LABELS[cat],
            'is_total': cat == '__total__',
            'now_so_far': now_so_far,
            'last_same': last_same,
            'so_far_change': _pct_change(now_so_far, last_same),
            'projected': projected,
            'last_full': last_full,
            'projected_change': _pct_change(projected, last_full),
        })

    return {
        'months': month_rows,
        'comparison': comparison,
        'new_keys': new_keys,
        'cur_label': f'{calendar.month_name[cur_key[1]]} {cur_key[0]}',
        'prev_label': f'{calendar.month_name[prev_key[1]]} {prev_key[0]}',
        'elapsed': n,
        'days_cur': days_cur,
        'days_prev': days_prev,
        'has_prev': bool(prev['cat']),
        'all_time': {k: sum(m['cat'].get(k, 0) for m in months.values()) for k, _ in STAT_CATEGORIES},
    }


def _stats_rows(db):
    """Tasks plus filed referral documents, as uniform rows for _build_stats.

    Fax/email referrals are counted from the Document Archive (what actually
    arrived, dated by when it was received) rather than from the tasks they
    spawned, so referrals filed from existing callbacks or filed before tasks
    were auto-created still count. A referral document whose task is already
    counted as a new patient (Halaxy / AI booking / referral drop) is skipped
    so the same person isn't counted twice. Deleted documents are ignored."""
    tasks = db.execute(
        "SELECT id, created_at, intake_source, intake_kind, source_label FROM tasks "
        "WHERE COALESCE(outcome_type, '') != 'deleted' AND (gmail_message_id IS NULL OR gmail_message_id NOT LIKE '<training-%')"
    ).fetchall()
    rows, counted_new = [], set()
    for t in tasks:
        cat = _stat_category(t['intake_source'], t['intake_kind'], t['source_label'])
        if cat == 'fax_email_referral':
            continue  # represented by its document below
        if cat in NEW_PATIENT_KEYS:
            counted_new.add(t['id'])
        rows.append(t)
    docs = db.execute(
        "SELECT received_at, source, linked_task_id FROM fax_documents "
        "WHERE category = 'referral' AND dismissed_at IS NULL"
    ).fetchall()
    for d in docs:
        if d['linked_task_id'] in counted_new:
            continue
        rows.append({'created_at': d['received_at'], 'intake_source': None, 'intake_kind': None,
                     'source_label': 'Email referral' if d['source'] == 'email' else 'Fax referral'})
    return rows


@app.route('/stats')
@admin_required
def stats_page():
    include_fax = request.args.get('fax') != '0'  # on by default
    stats = _build_stats(_stats_rows(get_db()), datetime.now(SYDNEY_TZ).date(), include_fax)
    return render_template('stats.html', stats=stats, include_fax=include_fax,
                            categories=STAT_CATEGORIES)


@app.route('/documents/<hospital_slug>/<doc_key>')
def view_document(hospital_slug, doc_key):
    path = DOCS_DIR / hospital_slug / f'{doc_key}.pdf'
    if not path.exists():
        flash('Not uploaded yet.', 'warning')
        return redirect(url_for('documents_page'))
    return send_file(str(path), mimetype='application/pdf')


@app.route('/documents/extra/<doc_key>')
def view_extra_document(doc_key):
    path = DOCS_DIR / f'{doc_key}.pdf'
    if not path.exists():
        flash('Not uploaded yet.', 'warning')
        return redirect(url_for('documents_page'))
    return send_file(str(path), mimetype='application/pdf')


# ---------- task queue ----------

def _time_ago(iso_str):
    if not iso_str:
        return None
    then = datetime.fromisoformat(iso_str)
    delta = datetime.now(timezone.utc) - then
    mins = int(delta.total_seconds() // 60)
    if mins < 1:
        return 'just now'
    if mins < 60:
        return f'{mins}m ago'
    hours = mins // 60
    if hours < 24:
        return f'{hours}h ago'
    return f'{hours // 24}d ago'


URGENCY_LEVELS = {
    'red': 'Within hours',
    'yellow': 'Within 24 hours',
    'green': 'Can wait',
}
_URGENCY_ORDER_SQL = "CASE t.urgency WHEN 'red' THEN 0 WHEN 'yellow' THEN 1 WHEN 'green' THEN 2 ELSE 3 END"


@app.route('/')
def queue():
    db = get_db()
    is_delegate = session.get('role') not in FULL_ACCESS_ROLES
    valid_views = ('mine', 'questions') if is_delegate else ('untouched', 'mine', 'questions')
    view = request.args.get('view', 'mine' if is_delegate else 'untouched')
    if view not in valid_views:
        view = valid_views[0]

    if view == 'questions':
        rows = db.execute(
            "SELECT t.*, u.display_name AS claimed_by_name FROM tasks t "
            "LEFT JOIN users u ON u.id = t.claimed_by_id "
            f"WHERE t.pending_question_for = ? ORDER BY {_URGENCY_ORDER_SQL}, t.created_at ASC",
            (session['user_id'],),
        ).fetchall()
    elif view == 'mine':
        rows = db.execute(
            "SELECT t.*, u.display_name AS claimed_by_name FROM tasks t "
            "LEFT JOIN users u ON u.id = t.claimed_by_id "
            "WHERE t.status = 'claimed' AND t.claimed_by_id = ? "
            f"ORDER BY {_URGENCY_ORDER_SQL}, t.claimed_at ASC",
            (session['user_id'],),
        ).fetchall()
    else:  # untouched (full-access only)
        rows = db.execute(
            "SELECT t.*, u.display_name AS claimed_by_name FROM tasks t "
            "LEFT JOIN users u ON u.id = t.claimed_by_id "
            "WHERE t.status = 'open' "
            f"ORDER BY {_URGENCY_ORDER_SQL}, t.created_at ASC"
        ).fetchall()

    attachment_task_ids = [r['id'] for r in rows if r['attachment_filename']]
    filed_task_ids = set()
    if attachment_task_ids:
        placeholders = ','.join('?' * len(attachment_task_ids))
        filed_task_ids = {
            row['linked_task_id'] for row in db.execute(
                f'SELECT linked_task_id FROM fax_documents WHERE linked_task_id IN ({placeholders}) '
                'AND category IS NOT NULL AND dismissed_at IS NULL',
                attachment_task_ids,
            ).fetchall()
        }

    tasks = []
    for r in rows:
        task = dict(r)
        task['claimed_ago'] = _time_ago(r['claimed_at'])
        task['referral_filed'] = r['id'] in filed_task_ids
        notes = db.execute(
            "SELECT tn.*, u.display_name AS author_name FROM task_notes tn "
            "LEFT JOIN users u ON u.id = tn.author_id "
            "WHERE tn.task_id = ? ORDER BY tn.created_at DESC",
            (r['id'],),
        ).fetchall()
        task['notes'] = notes
        tasks.append(task)

    sources = sorted({t['source_label'] for t in tasks if t['source_label']})
    untouched_count = mine_count = 0
    # Anyone can hand a task to anyone else (staff to staff, or back to Dr Tu / Sally).
    handoff_targets = db.execute(
        "SELECT id, display_name FROM users WHERE active = 1 AND id != ? ORDER BY display_name",
        (session['user_id'],),
    ).fetchall()
    if not is_delegate:
        untouched_count = db.execute("SELECT COUNT(*) AS n FROM tasks WHERE status = 'open'").fetchone()['n']
        mine_count = db.execute(
            "SELECT COUNT(*) AS n FROM tasks WHERE status = 'claimed' AND claimed_by_id = ?",
            (session['user_id'],),
        ).fetchone()['n']
    questions_count = db.execute(
        "SELECT COUNT(*) AS n FROM tasks WHERE pending_question_for = ?", (session['user_id'],)
    ).fetchone()['n']

    notify_targets = []
    if not is_delegate:
        notify_targets = db.execute(
            "SELECT id, display_name FROM users WHERE active = 1 AND id != ? "
            "AND phone_number IS NOT NULL AND phone_number != '' ORDER BY display_name",
            (session['user_id'],),
        ).fetchall()

    return render_template(
        'queue.html', tasks=tasks, sources=sources, handoff_targets=handoff_targets,
        is_delegate=is_delegate, view=view, untouched_count=untouched_count, mine_count=mine_count,
        questions_count=questions_count, notify_targets=notify_targets, urgency_levels=URGENCY_LEVELS,
        has_ai_key=bool(cfg('anthropic_api_key')),
        clinic_panel=_clinic_panel(db, current_user()),
    )


@app.route('/task/new', methods=['GET', 'POST'])
def new_task():
    """Any logged-in person can raise a task themselves - e.g. "Move the 4/2/27
    endoscopy patient to another date". It lands as an ordinary task: it starts
    in the creator's own box (or someone else's, or the unassigned pool for Dr
    Tu / Sally), and can then be handed on, asked about, timed and resolved
    like any other."""
    db = get_db()
    user = current_user()
    people = db.execute(
        "SELECT id, display_name FROM users WHERE active = 1 AND id != ? ORDER BY display_name", (user['id'],)
    ).fetchall()

    if request.method == 'POST':
        title = request.form.get('title', '').strip()
        details = request.form.get('details', '').strip()
        assign_to = request.form.get('assign_to', 'me')
        if not title:
            flash('Give the task a title - what it is about.', 'danger')
            return render_template('new_task.html', people=people, user=user)

        owner = None
        if assign_to == 'me':
            owner = user
        elif assign_to != 'pool':
            owner = db.execute('SELECT * FROM users WHERE id = ? AND active = 1', (assign_to,)).fetchone()
            if not owner:
                flash('Choose who the task is for.', 'danger')
                return render_template('new_task.html', people=people, user=user)

        minutes_val = None
        raw_minutes = request.form.get('minutes', '').strip()
        if raw_minutes:
            try:
                minutes_val = float(raw_minutes)
                if minutes_val <= 0:
                    raise ValueError
            except ValueError:
                flash('Minutes needs to be a number above zero.', 'danger')
                return render_template('new_task.html', people=people, user=user)

        now = datetime.now(timezone.utc).isoformat()
        cur = db.execute(
            'INSERT INTO tasks (created_at, patient_name, message_text, source_label, intake_kind, status, '
            'claimed_by_id, claimed_at) VALUES (?, ?, ?, ?, ?, ?, ?, ?)',
            (now, title, details or None, f"Staff task - {user['display_name']}", 'staff_task',
             'claimed' if owner else 'open', owner['id'] if owner else None, now if owner else None),
        )
        task_id = cur.lastrowid
        if not owner:
            where = 'left unassigned for Dr Tu / Sally'
        elif owner['id'] == user['id']:
            where = 'kept by them'
        else:
            where = f"assigned to {owner['display_name']}"
        db.execute(
            'INSERT INTO task_notes (task_id, author_id, created_at, note) VALUES (?, ?, ?, ?)',
            (task_id, user['id'], now, f"Task created by {user['display_name']} ({where})."),
        )
        _log_time(db, task_id, user, minutes_val, now)
        db.commit()
        flash('Task created' + (' and put in your box.' if owner and owner['id'] == user['id']
                                else f" - {where}."), 'success')
        return redirect(url_for('queue', view='mine' if owner and owner['id'] == user['id'] else None))

    return render_template('new_task.html', people=people, user=user)


@app.route('/task/<int:task_id>/claim', methods=['POST'])
def claim_task(task_id):
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can pull tasks from the untouched pool — ask them to hand it to you.', 'warning')
        return redirect(url_for('queue'))
    db = get_db()
    task = db.execute('SELECT * FROM tasks WHERE id = ?', (task_id,)).fetchone()
    if not task or task['status'] != 'open':
        flash('That task is no longer available.', 'warning')
        return redirect(url_for('queue'))
    db.execute(
        "UPDATE tasks SET status = 'claimed', claimed_by_id = ?, claimed_at = ? WHERE id = ?",
        (session['user_id'], datetime.now(timezone.utc).isoformat(), task_id),
    )
    db.commit()
    return redirect(url_for('queue', view='mine'))


@app.route('/task/<int:task_id>/urgency', methods=['POST'])
def set_urgency(task_id):
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can set urgency.', 'warning')
        return redirect(url_for('queue'))
    db = get_db()
    task = db.execute('SELECT * FROM tasks WHERE id = ?', (task_id,)).fetchone()
    urgency = request.form.get('urgency', '').strip()
    if not task or task['status'] == 'done':
        flash('That task is already resolved.', 'warning')
        return redirect(url_for('queue'))
    if urgency not in URGENCY_LEVELS:
        flash('Choose a valid urgency.', 'warning')
        return redirect(url_for('queue'))
    db.execute('UPDATE tasks SET urgency = ? WHERE id = ?', (urgency, task_id))
    db.commit()
    flash(f'Marked {URGENCY_LEVELS[urgency]}.', 'success')
    return redirect(url_for('queue'))


@app.route('/task/<int:task_id>/handoff', methods=['POST'])
def handoff_task(task_id):
    back = request.referrer or url_for('queue')
    db = get_db()
    task = db.execute('SELECT * FROM tasks WHERE id = ?', (task_id,)).fetchone()
    if not task or task['status'] == 'done':
        flash('That task is already resolved.', 'warning')
        return redirect(back)
    if not _can_manage_task(task):
        flash('That task is not assigned to you.', 'warning')
        return redirect(back)

    user = current_user()
    target_id = request.form.get('target_id')
    instructions = request.form.get('instructions', '').strip()
    target = db.execute("SELECT * FROM users WHERE id = ? AND active = 1", (target_id,)).fetchone()
    if not target:
        flash('Choose who to hand this off to.', 'warning')
        return redirect(back)
    if target['id'] == user['id']:
        flash('Choose someone else to hand this to.', 'warning')
        return redirect(back)

    minutes_val, error = _parse_minutes(user, request.form.get('minutes'))
    if error:
        flash(error, 'warning')
        return redirect(back)

    urgency = request.form.get('urgency', '').strip()
    set_urgency_now = user['role'] in FULL_ACCESS_ROLES and urgency in URGENCY_LEVELS

    now = datetime.now(timezone.utc).isoformat()
    if set_urgency_now:
        db.execute(
            "UPDATE tasks SET status = 'claimed', claimed_by_id = ?, claimed_at = ?, "
            "pending_question_for = NULL, urgency = ? WHERE id = ?",
            (target['id'], now, urgency, task_id),
        )
    else:
        db.execute(
            "UPDATE tasks SET status = 'claimed', claimed_by_id = ?, claimed_at = ?, "
            "pending_question_for = NULL WHERE id = ?",
            (target['id'], now, task_id),
        )
    note = (f"Handed to {target['display_name']} by {user['display_name']}: {instructions}" if instructions
            else f"Handed to {target['display_name']} by {user['display_name']} — "
                 "no specific instructions, just call and find out what's needed.")
    if set_urgency_now:
        note += f' [{URGENCY_LEVELS[urgency]}]'
    db.execute(
        'INSERT INTO task_notes (task_id, author_id, created_at, note) VALUES (?, ?, ?, ?)',
        (task_id, user['id'], now, note),
    )
    _log_time(db, task_id, user, minutes_val, now)
    db.commit()
    paid_note = f' ({minutes_val:g} min logged)' if minutes_val else ''
    flash(f"Handed off to {target['display_name']}{paid_note}.", 'success')
    return redirect(back)


@app.route('/task/<int:task_id>/notify-urgent', methods=['POST'])
def notify_urgent(task_id):
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can send urgent notifications.', 'warning')
        return redirect(url_for('queue'))
    db = get_db()
    task = db.execute('SELECT * FROM tasks WHERE id = ?', (task_id,)).fetchone()
    target_id = request.form.get('target_id', '').strip()
    note = request.form.get('note', '').strip()
    target = db.execute('SELECT * FROM users WHERE id = ? AND active = 1', (target_id,)).fetchone()
    if not task or task['status'] == 'done' or not target:
        flash('Could not send that notification.', 'warning')
        return redirect(url_for('queue'))
    if not target['phone_number']:
        flash(f'{target["display_name"]} has no phone number saved — add one under Users first.', 'warning')
        return redirect(url_for('queue'))

    # Deliberately no patient details in the text itself - SMS isn't secure.
    # It's just a "look now" ping; the real detail lives in the app.
    message = f"Urgent from {session.get('display_name')}: please check Callback Manager " \
              "for something that needs action in the next few hours."
    if note:
        message += f' ({note})'
    error = _send_sms(target['phone_number'], message, purpose='Urgent ping to staff', task_id=task_id)
    if error:
        flash(f'Could not send SMS: {error}', 'danger')
        return redirect(url_for('queue'))

    now = datetime.now(timezone.utc).isoformat()
    db.execute(
        'INSERT INTO task_notes (task_id, author_id, created_at, note) VALUES (?, ?, ?, ?)',
        (task_id, session['user_id'], now, f"Sent an urgent SMS to {target['display_name']}."),
    )
    db.commit()
    flash(f"Urgent SMS sent to {target['display_name']}.", 'success')
    return redirect(url_for('queue'))


@app.route('/task/<int:task_id>/confirm-appointment', methods=['GET', 'POST'])
def confirm_appointment(task_id):
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can send appointment confirmations.', 'warning')
        return redirect(url_for('queue'))
    db = get_db()
    task = db.execute('SELECT * FROM tasks WHERE id = ?', (task_id,)).fetchone()
    if not task or task['intake_source'] != 'solium' or task['intake_kind'] != 'appointment_new':
        flash('That option is only for new Solium AI-booked appointments.', 'warning')
        return redirect(url_for('queue'))
    if not task['phone_number']:
        flash('No phone number on this task to text.', 'warning')
        return redirect(url_for('queue'))

    reply_email = cfg('patient_reply_email', '')
    when_match = re.search(r'\bon\s+(.+)$', task['message_text'] or '', re.IGNORECASE)
    appointment_when = when_match.group(1).strip().rstrip('.') if when_match else (task['message_text'] or '').strip()

    default_message = f"Welcome to Shore Gastroenterology. Your appointment is confirmed on {appointment_when}."
    if reply_email:
        default_message += (
            f' Please reply by email to {reply_email} with your name, DOB, and email address.'
            f' Please send your referral (PDF or screenshot photo) to {reply_email} so we can '
            'also send you our clinic information.'
        )

    if request.method == 'POST':
        message = request.form.get('message', '').strip()
        if not message:
            flash('Message cannot be empty.', 'danger')
            return render_template('confirm_appointment.html', task=task, default_message=message)
        error = _send_sms(task['phone_number'], message, alpha_tag=cfg('patient_sms_alpha_tag', 'DrJeffreyTu'),
                          purpose='Appointment confirmation', task_id=task_id)
        if error:
            flash(f'Could not send SMS: {error}', 'danger')
            return render_template('confirm_appointment.html', task=task, default_message=message)
        now = datetime.now(timezone.utc).isoformat()
        db.execute(
            'INSERT INTO task_notes (task_id, author_id, created_at, note) VALUES (?, ?, ?, ?)',
            (task_id, session['user_id'], now, f'Sent appointment-confirmation SMS to patient: "{message}"'),
        )
        db.commit()
        flash('Confirmation SMS sent to patient.', 'success')
        return redirect(url_for('queue'))

    return render_template('confirm_appointment.html', task=task, default_message=default_message)


@app.route('/task/<int:task_id>/text-referral-ack', methods=['GET', 'POST'])
def text_referral_ack(task_id):
    """One-tap SMS for a parsed referral that just needs a call-to-book -
    acknowledges receipt and points the patient at the phone number/booking
    site, with no appointment details to fill in (unlike Confirm appointment,
    which is for a Solium AI booking that already has a time)."""
    db = get_db()
    task = db.execute('SELECT * FROM tasks WHERE id = ?', (task_id,)).fetchone()
    if not task:
        flash('Task not found.', 'warning')
        return redirect(url_for('queue'))
    if not _can_manage_task(task):
        flash('That task is not assigned to you.', 'warning')
        return redirect(url_for('queue'))

    greeting = f"Dear {task['patient_name']}," if task['patient_name'] else 'Hello,'
    default_message = (
        f'{greeting} we acknowledged receiving the referral from your GP. If you would like to '
        'make an appointment, please call our office on (0272458903) or book online at '
        'www.jeffreytu.com.'
    )

    if request.method == 'POST':
        phone_number = request.form.get('phone_number', '').strip() or task['phone_number']
        message = request.form.get('message', '').strip()
        if not phone_number:
            flash('Enter a phone number to text.', 'danger')
            return render_template('text_referral_ack.html', task=task, default_message=message)
        if not message:
            flash('Message cannot be empty.', 'danger')
            return render_template('text_referral_ack.html', task=task, default_message=message)
        error = _send_sms(phone_number, message, alpha_tag=cfg('patient_sms_alpha_tag', 'DrJeffreyTu'),
                          purpose='Referral acknowledgement', task_id=task_id)
        if error:
            flash(f'Could not send SMS: {error}', 'danger')
            return render_template('text_referral_ack.html', task=task, default_message=message)
        now = datetime.now(timezone.utc).isoformat()
        if not task['phone_number']:
            db.execute('UPDATE tasks SET phone_number = ? WHERE id = ?', (phone_number, task_id))
        db.execute('UPDATE tasks SET referral_ack_sms_sent_at = ? WHERE id = ?', (now, task_id))
        db.execute(
            'INSERT INTO task_notes (task_id, author_id, created_at, note) VALUES (?, ?, ?, ?)',
            (task_id, session['user_id'], now, f'Sent referral-acknowledgement SMS to patient: "{message}"'),
        )
        db.commit()
        flash('Referral-acknowledgement SMS sent to patient.', 'success')
        return redirect(url_for('queue'))

    return render_template('text_referral_ack.html', task=task, default_message=default_message)


@app.route('/task/<int:task_id>/unclaim', methods=['POST'])
def unclaim_task(task_id):
    db = get_db()
    task = db.execute('SELECT * FROM tasks WHERE id = ?', (task_id,)).fetchone()
    if task and task['status'] == 'claimed' and _can_manage_task(task):
        db.execute(
            "UPDATE tasks SET status = 'open', claimed_by_id = NULL, claimed_at = NULL, "
            "pending_question_for = NULL WHERE id = ?",
            (task_id,),
        )
        db.execute(
            'INSERT INTO task_notes (task_id, author_id, created_at, note) VALUES (?, ?, ?, ?)',
            (task_id, session['user_id'], datetime.now(timezone.utc).isoformat(),
             f"Released back to the open queue by {session.get('display_name')}."),
        )
        db.commit()
    return redirect(url_for('queue'))


def _get_or_create_task_fax_row(db, task):
    """Returns the fax_documents row backing this task's attachment - reuses
    an existing unfiled one (e.g. left behind by an AI attempt that couldn't
    place it) instead of copying the PDF into FAX_DIR a second time. Returns
    None if there's no attachment file to copy."""
    fax = db.execute(
        'SELECT * FROM fax_documents WHERE linked_task_id = ? AND category IS NULL AND dismissed_at IS NULL',
        (task['id'],),
    ).fetchone()
    if fax:
        return fax
    attachment_path = REFERRAL_DIR / task['attachment_filename']
    if not attachment_path.exists():
        return None
    cur = db.execute(
        'INSERT INTO fax_documents (received_at, pdf_filename, linked_task_id, source, patient_name) '
        'VALUES (?, ?, ?, ?, ?)',
        (task['created_at'], '', task['id'], 'task', task['patient_name']),
    )
    fax_id = cur.lastrowid
    filename = f'{fax_id}.pdf'
    (FAX_DIR / filename).write_bytes(attachment_path.read_bytes())
    db.execute('UPDATE fax_documents SET pdf_filename = ? WHERE id = ?', (filename, fax_id))
    return db.execute('SELECT * FROM fax_documents WHERE id = ?', (fax_id,)).fetchone()


@app.route('/task/<int:task_id>/file-referral', methods=['POST'])
def file_task_referral(task_id):
    """Files this task's attached referral into the central Document Archive
    (same place as fax/email referrals) so it's never lost - available to
    whoever handled the task, not just full-access users, whether the task
    is still active or already resolved. Doesn't create a new task;
    linked_task_id just points back to this one."""
    back = request.referrer or url_for('queue')
    db = get_db()
    task = db.execute('SELECT * FROM tasks WHERE id = ?', (task_id,)).fetchone()
    if not task:
        flash('Task not found.', 'warning')
        return redirect(back)
    if not _can_manage_task(task):
        flash('That task is not assigned to you.', 'warning')
        return redirect(back)
    if not task['attachment_filename']:
        flash('This task has no referral document attached to file.', 'warning')
        return redirect(back)
    already = db.execute(
        'SELECT id FROM fax_documents WHERE linked_task_id = ? AND category IS NOT NULL AND dismissed_at IS NULL',
        (task_id,),
    ).fetchone()
    if already:
        flash('This referral has already been filed.', 'warning')
        return redirect(back)

    fax = _get_or_create_task_fax_row(db, task)
    if not fax:
        flash('The attached file is missing.', 'warning')
        return redirect(back)

    now = datetime.now(timezone.utc).isoformat()
    db.execute(
        "UPDATE fax_documents SET category = 'referral', patient_name = ?, filed_by_id = ?, filed_at = ? "
        "WHERE id = ?",
        (task['patient_name'], session['user_id'], now, fax['id']),
    )
    db.commit()
    flash('Referral filed in the Document Archive.', 'success')
    return redirect(back)


@app.route('/task/<int:task_id>/ai-file-referral', methods=['POST'])
def ai_file_task_referral(task_id):
    """Lets AI read a task's attachment and file it under whatever it
    actually is (referral/pathology/radiology/correspondence) rather than
    assuming referral - for the backlog of already-resolved tasks that still
    need their document filed centrally. Dr Tu/Sally only, same as the other
    AI actions."""
    back = request.referrer or url_for('queue')
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can use AI filing.', 'warning')
        return redirect(back)
    db = get_db()
    task = db.execute('SELECT * FROM tasks WHERE id = ?', (task_id,)).fetchone()
    if not task:
        flash('Task not found.', 'warning')
        return redirect(back)
    if not task['attachment_filename']:
        flash('This task has no document attached to file.', 'warning')
        return redirect(back)
    already = db.execute(
        'SELECT id FROM fax_documents WHERE linked_task_id = ? AND category IS NOT NULL AND dismissed_at IS NULL',
        (task_id,),
    ).fetchone()
    if already:
        flash('This has already been filed.', 'warning')
        return redirect(back)
    if not cfg('anthropic_api_key'):
        flash('Set up the Anthropic API key under Settings first.', 'warning')
        return redirect(back)

    fax = _get_or_create_task_fax_row(db, task)
    if not fax:
        flash('The attached file is missing.', 'warning')
        return redirect(back)

    outcome = _ai_analyze_and_file_one(db, fax, session['user_id'])
    db.commit()

    if outcome['filed']:
        flash(f"AI filed as {FAX_CATEGORIES[outcome['category']]} — {outcome['patient_name']}.", 'success')
    elif outcome['reason'] == 'category unclear':
        flash("AI couldn't confidently tell what this is — file it from the Fax Inbox instead.", 'warning')
    elif outcome['reason'] == 'no patient name found':
        flash("AI couldn't find a patient name — file it from the Fax Inbox instead.", 'warning')
    else:
        flash(f"AI could not read this one: {outcome['reason']}", 'danger')
    return redirect(back)


@app.route('/task/<int:task_id>/note', methods=['POST'])
def add_task_note(task_id):
    db = get_db()
    task = db.execute('SELECT * FROM tasks WHERE id = ?', (task_id,)).fetchone()
    note = request.form.get('note', '').strip()
    if not task or task['status'] == 'done':
        flash('That task is already resolved.', 'warning')
        return redirect(url_for('queue'))
    if not _can_manage_task(task):
        flash('Claim this task first before logging an attempt.', 'warning')
        return redirect(url_for('queue'))
    if not note:
        flash('Enter a note before logging it.', 'warning')
        return redirect(url_for('queue'))

    user = current_user()
    minutes_val, error = _parse_minutes(user, request.form.get('minutes'))
    if error:
        flash(error, 'warning')
        return redirect(url_for('queue'))

    now = datetime.now(timezone.utc).isoformat()
    db.execute(
        'INSERT INTO task_notes (task_id, author_id, created_at, note) VALUES (?, ?, ?, ?)',
        (task_id, user['id'], now, note),
    )
    _log_time(db, task_id, user, minutes_val, now)
    db.commit()
    time_note = f' ({minutes_val:g} min logged)' if minutes_val else ''
    flash(f'Attempt logged{time_note} — task stays claimed and active.', 'success')
    return redirect(url_for('queue'))


# Asking a question never changes who owns the task - it's purely a side
# channel so the owner can get input without palming the work off.

@app.route('/task/<int:task_id>/ask', methods=['POST'])
def ask_question(task_id):
    db = get_db()
    task = db.execute('SELECT * FROM tasks WHERE id = ?', (task_id,)).fetchone()
    target_id = request.form.get('target_id', '').strip()
    question = request.form.get('question', '').strip()
    if not task or task['status'] == 'done':
        flash('That task is already resolved.', 'warning')
        return redirect(url_for('queue'))
    if not _can_manage_task(task):
        flash('That task is not assigned to you.', 'warning')
        return redirect(url_for('queue'))
    if task['pending_question_for']:
        flash("There's already a question pending on this task — wait for that answer first.", 'warning')
        return redirect(url_for('queue'))
    target = db.execute('SELECT * FROM users WHERE id = ? AND active = 1', (target_id,)).fetchone()
    if not target or not question:
        flash('Choose who to ask and type your question.', 'warning')
        return redirect(url_for('queue'))

    user = current_user()
    now = datetime.now(timezone.utc).isoformat()
    db.execute('UPDATE tasks SET pending_question_for = ? WHERE id = ?', (target['id'], task_id))
    db.execute(
        'INSERT INTO task_notes (task_id, author_id, created_at, note) VALUES (?, ?, ?, ?)',
        (task_id, user['id'], now, f"Question for {target['display_name']}: {question}"),
    )
    db.commit()
    flash(f"Question sent to {target['display_name']} — still your task, they're just answering.", 'success')
    return redirect(url_for('queue'))


@app.route('/task/<int:task_id>/answer', methods=['POST'])
def answer_question(task_id):
    db = get_db()
    task = db.execute('SELECT * FROM tasks WHERE id = ?', (task_id,)).fetchone()
    answer = request.form.get('answer', '').strip()
    if not task or task['pending_question_for'] != session.get('user_id'):
        flash('No question waiting for you on that task.', 'warning')
        return redirect(url_for('queue', view='questions'))
    if not answer:
        flash('Type an answer first.', 'warning')
        return redirect(url_for('queue', view='questions'))

    user = current_user()
    now = datetime.now(timezone.utc).isoformat()
    db.execute('UPDATE tasks SET pending_question_for = NULL WHERE id = ?', (task_id,))
    db.execute(
        'INSERT INTO task_notes (task_id, author_id, created_at, note) VALUES (?, ?, ?, ?)',
        (task_id, user['id'], now, f"Answer from {user['display_name']}: {answer}"),
    )
    db.commit()
    flash('Answer sent back.', 'success')
    return redirect(url_for('queue', view='questions'))


@app.route('/task/<int:task_id>/resolve', methods=['GET', 'POST'])
def resolve_task(task_id):
    db = get_db()
    task = db.execute('SELECT * FROM tasks WHERE id = ?', (task_id,)).fetchone()
    if not task or task['status'] == 'done':
        flash('That task is already resolved.', 'warning')
        return redirect(url_for('queue'))
    if not _can_manage_task(task):
        flash('That task is not assigned to you.', 'warning')
        return redirect(url_for('queue'))
    notes = db.execute(
        "SELECT tn.*, u.display_name AS author_name FROM task_notes tn "
        "LEFT JOIN users u ON u.id = tn.author_id "
        "WHERE tn.task_id = ? ORDER BY tn.created_at ASC",
        (task_id,),
    ).fetchall()

    if request.method == 'POST':
        outcome_note = request.form.get('outcome_note', '').strip()
        user = current_user()
        minutes_val, error = _parse_minutes(user, request.form.get('minutes'))
        if error:
            flash(error, 'warning')
            return render_template('resolve.html', task=task, notes=notes)

        now = datetime.now(timezone.utc).isoformat()
        db.execute(
            "UPDATE tasks SET status = 'done', outcome_type = 'completed', outcome_note = ?, "
            "actioned_by_id = ?, actioned_at = ?, pending_question_for = NULL, "
            "claimed_by_id = COALESCE(claimed_by_id, ?) WHERE id = ?",
            (outcome_note, user['id'], now, user['id'], task_id),
        )
        _log_time(db, task_id, user, minutes_val, now)
        db.commit()
        flash('Task resolved and archived.', 'success')
        return redirect(url_for('queue'))

    return render_template('resolve.html', task=task, notes=notes)


def _quick_archive_one(db, task_id, user, now):
    """Shared by the single quick-archive route and bulk-resolve. Returns
    True if it archived the task, False if it was already done/missing."""
    task = db.execute('SELECT * FROM tasks WHERE id = ?', (task_id,)).fetchone()
    if not task or task['status'] == 'done':
        return False
    db.execute(
        "UPDATE tasks SET status = 'done', outcome_type = 'completed', outcome_note = ?, "
        "actioned_by_id = ?, actioned_at = ?, pending_question_for = NULL, "
        "claimed_by_id = COALESCE(claimed_by_id, ?) WHERE id = ?",
        ('Quick-archived from the queue.', user['id'], now, user['id'], task_id),
    )
    return True


@app.route('/task/<int:task_id>/quick-archive', methods=['POST'])
def quick_archive_task(task_id):
    """One-click archive for Dr Tu/Sally - skips the outcome-note form for
    tasks that don't need one on record. Not available to delegates."""
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can quick-archive.', 'warning')
        return redirect(url_for('queue'))
    db = get_db()
    user = current_user()
    now = datetime.now(timezone.utc).isoformat()
    if not _quick_archive_one(db, task_id, user, now):
        flash('That task is already resolved.', 'warning')
        return redirect(url_for('queue'))
    db.commit()
    flash('Task archived.', 'success')
    return redirect(url_for('queue'))


@app.route('/task/<int:task_id>/delete', methods=['POST'])
def delete_task(task_id):
    """Dr Tu/Sally can clear a task straight from the queue without claiming
    it first. It is filed in the Archive with outcome 'Deleted' (so every
    message that ever came through is still on record, and the mailbox
    pollers never re-import it), and left out of the stats. Time already paid
    on it is left alone."""
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can delete tasks.', 'warning')
        return redirect(url_for('queue'))
    db = get_db()
    task = db.execute('SELECT status FROM tasks WHERE id = ?', (task_id,)).fetchone()
    if not task or task['status'] == 'done':
        flash('That task is already resolved.', 'warning')
        return redirect(request.referrer or url_for('queue'))
    user = current_user()
    db.execute(
        "UPDATE tasks SET status = 'done', outcome_type = 'deleted', outcome_note = ?, "
        "actioned_by_id = ?, actioned_at = ?, pending_question_for = NULL WHERE id = ?",
        ('Deleted from the queue.', user['id'], datetime.now(timezone.utc).isoformat(), task_id),
    )
    db.commit()
    flash('Task deleted - it is kept in the Archive.', 'success')
    return redirect(request.referrer or url_for('queue'))


@app.route('/tasks/bulk-resolve', methods=['POST'])
def bulk_resolve_tasks():
    """Resolve a whole checked selection from the queue at once - same as
    Quick Archive, just looped, so clearing a big backlog doesn't take one
    click per task. Only ever acts on tasks the requester can manage."""
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can bulk-resolve.', 'warning')
        return redirect(url_for('queue'))
    view = request.form.get('view', 'mine')
    task_ids = request.form.getlist('task_ids')
    if not task_ids:
        flash('Nothing selected.', 'warning')
        return redirect(url_for('queue', view=view))
    db = get_db()
    user = current_user()
    now = datetime.now(timezone.utc).isoformat()
    count = 0
    for raw_id in task_ids:
        try:
            task_id = int(raw_id)
        except ValueError:
            continue
        task = db.execute('SELECT * FROM tasks WHERE id = ?', (task_id,)).fetchone()
        if not task or not _can_manage_task(task):
            continue
        if _quick_archive_one(db, task_id, user, now):
            count += 1
    db.commit()
    flash(f'Resolved {count} task(s).', 'success')
    return redirect(url_for('queue', view=view))


@app.route('/task/<int:task_id>/sms', methods=['GET', 'POST'])
def text_patient(task_id):
    """One-way SMS to the patient - there's no inbound handling, so the
    message always needs to give them another way to actually reply."""
    db = get_db()
    task = db.execute('SELECT * FROM tasks WHERE id = ?', (task_id,)).fetchone()
    if not task or task['status'] == 'done':
        flash('That task is already resolved.', 'warning')
        return redirect(url_for('queue'))
    if not _can_manage_task(task):
        flash('That task is not assigned to you.', 'warning')
        return redirect(url_for('queue'))

    reply_email = cfg('patient_reply_email', '')
    default_message = ''
    if reply_email:
        default_message = f'Reply by email to {reply_email} if you need to get back to us.'

    if request.method == 'POST':
        phone_number = request.form.get('phone_number', '').strip() or task['phone_number']
        message = request.form.get('message', '').strip()
        if not phone_number:
            flash('Enter a phone number to text.', 'danger')
            return render_template('text_patient.html', task=task, default_message=message)
        if not message:
            flash('Message cannot be empty.', 'danger')
            return render_template('text_patient.html', task=task, default_message=message)
        error = _send_sms(phone_number, message, alpha_tag=cfg('patient_sms_alpha_tag', 'DrJeffreyTu'),
                          purpose='Text to patient', task_id=task_id)
        if error:
            flash(f'Could not send SMS: {error}', 'danger')
            return render_template('text_patient.html', task=task, default_message=message)
        now = datetime.now(timezone.utc).isoformat()
        if not task['phone_number']:
            db.execute('UPDATE tasks SET phone_number = ? WHERE id = ?', (phone_number, task_id))
        db.execute(
            'INSERT INTO task_notes (task_id, author_id, created_at, note) VALUES (?, ?, ?, ?)',
            (task_id, session['user_id'], now, f'Sent SMS to patient: "{message}"'),
        )
        db.commit()
        flash('SMS sent to patient.', 'success')
        return redirect(url_for('queue'))

    return render_template('text_patient.html', task=task, default_message=default_message)


@app.route('/task/<int:task_id>/email', methods=['GET', 'POST'])
def email_task(task_id):
    db = get_db()
    task = db.execute('SELECT * FROM tasks WHERE id = ?', (task_id,)).fetchone()
    if not task or task['status'] == 'done':
        flash('That task is already resolved.', 'warning')
        return redirect(url_for('queue'))
    if not _can_manage_task(task):
        flash('That task is not assigned to you.', 'warning')
        return redirect(url_for('queue'))
    templates = [dict(t) for t in db.execute('SELECT * FROM email_templates ORDER BY name').fetchall()]

    if request.method == 'POST':
        to_addr = request.form.get('to', '').strip()
        subject = request.form.get('subject', '').strip()
        body = request.form.get('body', '').strip()
        selected = request.form.getlist('attachments')
        selected_extra = request.form.getlist('extra_attachments')

        if not to_addr or not subject or not body:
            flash('Fill in the recipient, subject, and message.', 'danger')
            return render_template('email_task.html', task=task, hospitals=HOSPITALS,
                                    doc_types=DOC_TYPES, extra_docs=EXTRA_DOCS, templates=templates)

        doc_labels = dict(DOC_TYPES)
        attachments = []
        missing = []
        for item in selected:
            hospital, _, doc_key = item.partition('|')
            doc_label = doc_labels.get(doc_key)
            if not hospital or not doc_label:
                continue
            display_name = f'{hospital} - {doc_label}.pdf'
            path = DOCS_DIR / _hospital_slug(hospital) / f'{doc_key}.pdf'
            if path.exists():
                attachments.append((path, display_name))
            else:
                missing.append(display_name)

        extra_labels = dict(EXTRA_DOCS)
        for doc_key in selected_extra:
            doc_label = extra_labels.get(doc_key)
            if not doc_label:
                continue
            display_name = f'{doc_label}.pdf'
            path = DOCS_DIR / f'{doc_key}.pdf'
            if path.exists():
                attachments.append((path, display_name))
            else:
                missing.append(display_name)

        attachments += _uploaded_attachments()
        error = _send_email(to_addr, subject, body, attachments)
        if error:
            flash(f'Could not send email: {error}', 'danger')
            return render_template('email_task.html', task=task, hospitals=HOSPITALS,
                                    doc_types=DOC_TYPES, extra_docs=EXTRA_DOCS, templates=templates)

        user = current_user()
        note = f'Emailed {to_addr} — "{subject}"'
        if attachments:
            note += f' (attached {", ".join(name for _, name in attachments)})'
        if missing:
            note += f' (not uploaded, skipped: {", ".join(missing)})'
        db.execute(
            'INSERT INTO task_notes (task_id, author_id, created_at, note) VALUES (?, ?, ?, ?)',
            (task_id, user['id'], datetime.now(timezone.utc).isoformat(), note),
        )
        db.commit()
        if missing:
            flash(f'Email sent, but skipped {len(missing)} document(s) not uploaded yet: {", ".join(missing)}', 'warning')
        else:
            flash('Email sent.', 'success')
        return redirect(url_for('queue'))

    return render_template('email_task.html', task=task, hospitals=HOSPITALS,
                            doc_types=DOC_TYPES, extra_docs=EXTRA_DOCS, templates=templates)


@app.route('/compose', methods=['GET', 'POST'])
def compose_email():
    """A general-purpose "email anyone" page - not tied to a callback task,
    for anything that doesn't fit the patient-callback workflow."""
    db = get_db()
    templates = [dict(t) for t in db.execute('SELECT * FROM email_templates ORDER BY name').fetchall()]

    if request.method == 'POST':
        to_addr = request.form.get('to', '').strip()
        subject = request.form.get('subject', '').strip()
        body = request.form.get('body', '').strip()
        selected = request.form.getlist('attachments')
        selected_extra = request.form.getlist('extra_attachments')

        if not to_addr or not subject or not body:
            flash('Fill in the recipient, subject, and message.', 'danger')
            return render_template('compose_email.html', hospitals=HOSPITALS,
                                    doc_types=DOC_TYPES, extra_docs=EXTRA_DOCS, templates=templates)

        doc_labels = dict(DOC_TYPES)
        attachments = []
        missing = []
        for item in selected:
            hospital, _, doc_key = item.partition('|')
            doc_label = doc_labels.get(doc_key)
            if not hospital or not doc_label:
                continue
            display_name = f'{hospital} - {doc_label}.pdf'
            path = DOCS_DIR / _hospital_slug(hospital) / f'{doc_key}.pdf'
            if path.exists():
                attachments.append((path, display_name))
            else:
                missing.append(display_name)

        extra_labels = dict(EXTRA_DOCS)
        for doc_key in selected_extra:
            doc_label = extra_labels.get(doc_key)
            if not doc_label:
                continue
            display_name = f'{doc_label}.pdf'
            path = DOCS_DIR / f'{doc_key}.pdf'
            if path.exists():
                attachments.append((path, display_name))
            else:
                missing.append(display_name)

        attachments += _uploaded_attachments()
        error = _send_email(to_addr, subject, body, attachments)
        if error:
            flash(f'Could not send email: {error}', 'danger')
            return render_template('compose_email.html', hospitals=HOSPITALS,
                                    doc_types=DOC_TYPES, extra_docs=EXTRA_DOCS, templates=templates)

        user = current_user()
        note = f'{user["display_name"]} emailed {to_addr} — "{subject}"'
        if attachments:
            note += f' (attached {", ".join(name for _, name in attachments)})'
        if missing:
            note += f' (not uploaded, skipped: {", ".join(missing)})'
        db.execute(
            'INSERT INTO messages (author_id, created_at, body) VALUES (?, ?, ?)',
            (user['id'], datetime.now(timezone.utc).isoformat(), note),
        )
        db.commit()
        if missing:
            flash(f'Email sent, but skipped {len(missing)} document(s) not uploaded yet: {", ".join(missing)}', 'warning')
        else:
            flash('Email sent.', 'success')
        return redirect(url_for('compose_email'))

    return render_template('compose_email.html', hospitals=HOSPITALS,
                            doc_types=DOC_TYPES, extra_docs=EXTRA_DOCS, templates=templates)


@app.route('/task/<int:task_id>/reopen', methods=['POST'])
def reopen_task(task_id):
    db = get_db()
    task = db.execute('SELECT * FROM tasks WHERE id = ?', (task_id,)).fetchone()
    if not task or task['status'] != 'done':
        flash('That task is not archived.', 'warning')
        return redirect(url_for('archive'))
    already_paid = db.execute(
        'SELECT COUNT(*) AS n FROM payments WHERE task_id = ? AND payroll_run_id IS NOT NULL',
        (task_id,),
    ).fetchone()['n']
    if already_paid:
        flash("Can't reopen — a payment for this has already been included in a paid payroll run.", 'danger')
        return redirect(url_for('archive'))
    if session.get('role') not in FULL_ACCESS_ROLES and task['actioned_by_id'] != session.get('user_id'):
        flash('Only the person who resolved this (or Dr Tu/Sally) can reopen it.', 'warning')
        return redirect(url_for('archive'))

    db.execute('DELETE FROM payments WHERE task_id = ? AND payroll_run_id IS NULL', (task_id,))
    db.execute(
        "UPDATE tasks SET status = 'open', claimed_by_id = NULL, claimed_at = NULL, "
        "outcome_type = NULL, outcome_note = NULL, actioned_by_id = NULL, actioned_at = NULL, "
        "doctor_handled_at = NULL, doctor_handled_by_id = NULL WHERE id = ?",
        (task_id,),
    )
    db.execute(
        'INSERT INTO task_notes (task_id, author_id, created_at, note) VALUES (?, ?, ?, ?)',
        (task_id, session['user_id'], datetime.now(timezone.utc).isoformat(),
         f"Reopened by {session.get('display_name')} — was previously resolved as "
         f"\"{OUTCOME_LABELS.get(task['outcome_type'], task['outcome_type'])}\"."),
    )
    db.commit()
    flash('Reopened — back in the open queue.', 'success')
    return redirect(url_for('queue'))


@app.route('/task/<int:task_id>/reassign-actioned', methods=['POST'])
def reassign_actioned_task(task_id):
    """Reopens an already-resolved task and hands it straight to someone in
    one step - for the Document Archive's 'Actioned' referrals that still
    need a second look (e.g. checking a booking actually went through).
    Same payroll-safety guard as the plain Reopen: refuses if the original
    payment has already gone out in a paid run."""
    back = request.referrer or url_for('queue')
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can reassign an already-actioned task.', 'warning')
        return redirect(back)
    db = get_db()
    task = db.execute('SELECT * FROM tasks WHERE id = ?', (task_id,)).fetchone()
    if not task or task['status'] != 'done':
        flash('That task is not archived.', 'warning')
        return redirect(back)
    already_paid = db.execute(
        'SELECT COUNT(*) AS n FROM payments WHERE task_id = ? AND payroll_run_id IS NOT NULL',
        (task_id,),
    ).fetchone()['n']
    if already_paid:
        flash("Can't reassign — a payment for this has already been included in a paid payroll run.", 'danger')
        return redirect(back)
    target_id = request.form.get('target_id')
    target = db.execute("SELECT * FROM users WHERE id = ? AND active = 1", (target_id,)).fetchone()
    if not target:
        flash('Choose who to assign this to.', 'warning')
        return redirect(back)

    now = datetime.now(timezone.utc).isoformat()
    db.execute('DELETE FROM payments WHERE task_id = ? AND payroll_run_id IS NULL', (task_id,))
    db.execute(
        "UPDATE tasks SET status = 'claimed', claimed_by_id = ?, claimed_at = ?, "
        "outcome_type = NULL, outcome_note = NULL, actioned_by_id = NULL, actioned_at = NULL, "
        "doctor_handled_at = NULL, doctor_handled_by_id = NULL WHERE id = ?",
        (target['id'], now, task_id),
    )
    db.execute(
        'INSERT INTO task_notes (task_id, author_id, created_at, note) VALUES (?, ?, ?, ?)',
        (task_id, session['user_id'], now,
         f"Reopened and reassigned to {target['display_name']} by {session.get('display_name')} — "
         f"was previously resolved as \"{OUTCOME_LABELS.get(task['outcome_type'], task['outcome_type'])}\"."),
    )
    db.commit()
    flash(f"Reassigned to {target['display_name']}.", 'success')
    return redirect(back)


@app.route('/archive')
def archive():
    db = get_db()
    q = request.args.get('q', '').strip()
    query = (
        "SELECT t.*, u.display_name AS actioned_by_name, "
        "(SELECT COUNT(*) FROM payments p WHERE p.task_id = t.id AND p.payroll_run_id IS NOT NULL) AS paid_count "
        "FROM tasks t LEFT JOIN users u ON u.id = t.actioned_by_id WHERE t.status = 'done'"
    )
    params = []
    if session.get('role') not in FULL_ACCESS_ROLES:
        query += " AND t.actioned_by_id = ?"
        params.append(session['user_id'])
    if q:
        query += " AND (t.patient_name LIKE ? OR t.phone_number LIKE ? OR t.source_label LIKE ?)"
        like = f'%{q}%'
        params += [like, like, like]
    query += " ORDER BY t.actioned_at DESC LIMIT 200"
    tasks = db.execute(query, params).fetchall()

    attachment_task_ids = [t['id'] for t in tasks if t['attachment_filename']]
    filed_task_ids = set()
    if attachment_task_ids:
        placeholders = ','.join('?' * len(attachment_task_ids))
        filed_task_ids = {
            row['linked_task_id'] for row in db.execute(
                f'SELECT linked_task_id FROM fax_documents WHERE linked_task_id IN ({placeholders}) '
                'AND category IS NOT NULL AND dismissed_at IS NULL',
                attachment_task_ids,
            ).fetchall()
        }

    return render_template('archive.html', tasks=tasks, q=q, filed_task_ids=filed_task_ids,
                            has_ai_key=bool(cfg('anthropic_api_key')))


# ---------- time logging (not tied to a specific task) ----------

@app.route('/log-time', methods=['GET', 'POST'])
def log_time_page():
    user = current_user()
    if not user['hourly_rate'] and not user['clinic_hourly_rate'] and not user['office_hourly_rate']:
        flash("You're not set up for hourly pay, so there's nothing to log here.", 'warning')
        return redirect(url_for('queue'))
    db = get_db()

    if request.method == 'POST':
        kind = request.form.get('kind')
        raw_minutes = request.form.get('minutes', '').strip()
        try:
            minutes = float(raw_minutes)
        except ValueError:
            minutes = 0
        if minutes <= 0:
            flash('Enter how many minutes you spent.', 'danger')
            return redirect(url_for('log_time_page'))

        now = datetime.now(timezone.utc).isoformat()
        if kind == 'phone' and user['hourly_rate']:
            covered = _log_standalone_time(db, user, minutes, user['hourly_rate'], 'phone_time', now)
            db.commit()
            flash(f'Logged {minutes:g} min of telephone task time.'
                  + (' ' + _covered_message(covered, minutes) if covered > 0.01 else ''), 'success')
        elif kind == 'clinic' and user['clinic_hourly_rate']:
            covered = _log_standalone_time(db, user, minutes, user['clinic_hourly_rate'], 'clinic_time', now)
            db.commit()
            flash(f'Logged {minutes:g} min of off-office support hours.'
                  + (' ' + _covered_message(covered, minutes) if covered > 0.01 else ''), 'success')
        elif kind == 'office':
            flash('Office hours are marked by Dr Tu or Sally when you are in clinic - you do not log them yourself.', 'warning')
        else:
            flash('Could not log that.', 'danger')
        return redirect(url_for('log_time_page'))

    totals = db.execute(
        "SELECT COALESCE(SUM(amount), 0) AS total, COALESCE(SUM(minutes), 0) AS minutes "
        "FROM payments WHERE user_id = ? AND payroll_run_id IS NULL",
        (user['id'],),
    ).fetchone()
    recent = db.execute(
        "SELECT * FROM payments WHERE user_id = ? ORDER BY created_at DESC LIMIT 15",
        (user['id'],),
    ).fetchall()
    return render_template('log_time.html', user=user, totals=totals, recent=recent)


SMS_FAIL_WORDS = ('FAIL', 'INSUFFICIENT', 'INVALID', 'UNAPPROVED', 'NOT_ENABLED', 'ERROR', 'UNDELIVER',
                  'CANCEL', 'REJECT', 'BLOCK')


def _import_clicksend_history(db, days=60, max_pages=5):
    """Pull ClickSend's own record of what it handled and add anything not yet
    in sms_log. This is how messages sent before logging existed (or sent from
    anywhere else on the account) show up. Returns (added, error_or_None)."""
    username, api_key = cfg('clicksend_username'), cfg('clicksend_api_key')
    if not username or not api_key:
        return 0, 'ClickSend is not set up yet - configure it under Settings first.'
    known = {r['provider_message_id'] for r in db.execute(
        'SELECT provider_message_id FROM sms_log WHERE provider_message_id IS NOT NULL').fetchall()}
    now = datetime.now(timezone.utc)
    date_from = int((now - timedelta(days=days)).timestamp())
    added = 0
    for page in range(1, max_pages + 1):
        try:
            resp = requests.get(
                'https://rest.clicksend.com/v3/sms/history',
                params={'date_from': date_from, 'date_to': int(now.timestamp()), 'page': page, 'limit': 100},
                auth=HTTPBasicAuth(username, api_key), timeout=20,
            )
            data = resp.json()
        except Exception as e:
            logger.exception('ClickSend history fetch failed')
            return added, str(e)
        if resp.status_code != 200:
            return added, data.get('response_msg') or f'ClickSend answered HTTP {resp.status_code}.'
        items = ((data.get('data') or {}).get('data')) or []
        for it in items:
            mid = it.get('message_id')
            if not mid or mid in known:
                continue
            status_text = str(it.get('status') or it.get('status_text') or '')
            failed = any(w in status_text.upper() for w in SMS_FAIL_WORDS)
            try:
                when = datetime.fromtimestamp(int(it.get('date')), timezone.utc).isoformat()
            except (TypeError, ValueError):
                when = now.isoformat()
            db.execute(
                'INSERT INTO sms_log (created_at, to_number, from_tag, body, status, error, purpose, '
                'provider_message_id, provider_status, price, raw_response) '
                'VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)',
                (when, it.get('to'), it.get('from'), it.get('body'), 'failed' if failed else 'sent',
                 f'ClickSend reports: {status_text}' if failed else None, 'From ClickSend history', mid,
                 status_text, it.get('message_price'), str(it)[:3000]),
            )
            known.add(mid)
            added += 1
        if len(items) < 100:
            break
    db.commit()
    return added, None


@app.route('/sms-log', methods=['GET', 'POST'])
def sms_log_page():
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can see the SMS log.', 'warning')
        return redirect(url_for('queue'))
    db = get_db()
    if request.method == 'POST':
        action = request.form.get('action')
        if action == 'ack':
            db.execute("UPDATE sms_log SET acknowledged = 1 WHERE status = 'failed'")
            db.commit()
            flash('Marked all failed messages as seen. They stay in the log.', 'success')
        elif action == 'sync':
            added, error = _import_clicksend_history(db)
            if error:
                flash(f'Could not read ClickSend history: {error}'
                      + (f' ({added} added before that.)' if added else ''), 'danger')
            else:
                flash(f'Checked ClickSend history: {added} message(s) added to the log.', 'success')
        return redirect(url_for('sms_log_page', filter=request.args.get('filter')))

    only_failed = request.args.get('filter') == 'failed'
    rows = db.execute(
        "SELECT l.*, u.display_name AS sender_name FROM sms_log l LEFT JOIN users u ON u.id = l.sent_by_id "
        + ("WHERE l.status = 'failed' " if only_failed else '')
        + "ORDER BY l.created_at DESC LIMIT 300"
    ).fetchall()
    entries = []
    for r in rows:
        e = dict(r)
        e['when'] = _parse_iso(r['created_at']).astimezone(SYDNEY_TZ).strftime('%d %b %Y %I:%M %p').lstrip('0')
        entries.append(e)
    since = (datetime.now(timezone.utc) - timedelta(days=30)).isoformat()
    counts = db.execute(
        "SELECT COALESCE(SUM(status = 'sent'), 0) AS sent, COALESCE(SUM(status = 'failed'), 0) AS failed "
        "FROM sms_log WHERE created_at >= ?", (since,)
    ).fetchone()
    return render_template('sms_log.html', entries=entries, only_failed=only_failed,
                           sent_30=counts['sent'], failed_30=counts['failed'])


def _clinic_staff(db):
    return db.execute(
        "SELECT id, display_name, office_hourly_rate FROM users "
        "WHERE active = 1 AND office_hourly_rate IS NOT NULL AND office_hourly_rate > 0 "
        "ORDER BY display_name"
    ).fetchall()


def _clinic_panel(db, user):
    """Rows for the in-clinic switch on the queue page. Dr Tu / Sally get a
    Start/Stop per staff member; staff just see their own status."""
    full = user['role'] in FULL_ACCESS_ROLES
    now = datetime.now(timezone.utc)
    rows = []
    for u in _clinic_staff(db):
        if not full and u['id'] != user['id']:
            continue
        s = _open_clinic_session(db, u['id'])
        running = None
        if s:
            start = _parse_iso(s['start_at'])
            mins = (now - start).total_seconds() / 60.0
            running = {
                'id': s['id'],
                'since': start.astimezone(SYDNEY_TZ).strftime('%I:%M %p').lstrip('0').lower(),
                'for': f'{int(mins // 60)}h {int(mins % 60):02d}m',
                'long': mins > 10 * 60,
            }
        rows.append({'id': u['id'], 'name': u['display_name'], 'running': running})
    return rows


@app.route('/clinic/start', methods=['POST'])
def clinic_start():
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can mark clinic time.', 'warning')
        return redirect(url_for('queue'))
    db = get_db()
    staff = {u['id']: u for u in _clinic_staff(db)}
    uid = request.form.get('user_id', type=int)
    if uid not in staff:
        flash("That person isn't on an office rate.", 'warning')
    elif _open_clinic_session(db, uid):
        flash(f"{staff[uid]['display_name']} is already marked in clinic.", 'warning')
    else:
        db.execute(
            'INSERT INTO clinic_sessions (user_id, start_at, started_by_id) VALUES (?, ?, ?)',
            (uid, datetime.now(timezone.utc).isoformat(), session['user_id']),
        )
        db.commit()
        flash(f"{staff[uid]['display_name']} is now in clinic. Callback time during clinic won't be paid separately.", 'success')
    return redirect(request.referrer or url_for('queue'))


@app.route('/clinic/stop', methods=['POST'])
def clinic_stop():
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can mark clinic time.', 'warning')
        return redirect(url_for('queue'))
    db = get_db()
    s = db.execute('SELECT * FROM clinic_sessions WHERE id = ? AND end_at IS NULL',
                   (request.form.get('session_id', type=int),)).fetchone()
    if not s:
        flash('That clinic session is not running.', 'warning')
    else:
        mins = _close_clinic_session(db, s, datetime.now(timezone.utc), session['user_id'])
        db.commit()
        name = db.execute('SELECT display_name FROM users WHERE id = ?', (s['user_id'],)).fetchone()['display_name']
        flash(f'{name} clinic time ended: {int(mins // 60)}h {int(mins % 60):02d}m booked at the office rate.', 'success')
    return redirect(request.referrer or url_for('queue'))


@app.route('/clinic-sessions', methods=['GET', 'POST'])
def clinic_sessions_page():
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can manage clinic time.', 'warning')
        return redirect(url_for('queue'))
    db = get_db()
    staff = {u['id']: u for u in _clinic_staff(db)}

    if request.method == 'POST':
        action = request.form.get('action')
        if action == 'delete':
            s = db.execute('SELECT * FROM clinic_sessions WHERE id = ?',
                           (request.form.get('session_id', type=int),)).fetchone()
            pay = (db.execute('SELECT * FROM payments WHERE id = ?', (s['payment_id'],)).fetchone()
                   if s and s['payment_id'] else None)
            if not s:
                flash('Session not found.', 'warning')
            elif pay and pay['payroll_run_id']:
                flash('That session is already on a filed pay slip, so it cannot be removed.', 'warning')
            else:
                if pay:
                    db.execute('DELETE FROM payments WHERE id = ?', (pay['id'],))
                db.execute('DELETE FROM clinic_sessions WHERE id = ?', (s['id'],))
                db.commit()
                flash('Clinic session removed.', 'success')
        elif action == 'add':
            try:
                uid = int(request.form.get('user_id', ''))
                day = datetime.strptime(request.form.get('day', ''), '%Y-%m-%d').date()
                t_start = datetime.strptime(request.form.get('start', ''), '%H:%M').time()
                t_end = datetime.strptime(request.form.get('end', ''), '%H:%M').time()
            except ValueError:
                flash('Choose a person, a date, and start and end times.', 'warning')
                return redirect(url_for('clinic_sessions_page'))
            start = datetime.combine(day, t_start, tzinfo=SYDNEY_TZ).astimezone(timezone.utc)
            end = datetime.combine(day, t_end, tzinfo=SYDNEY_TZ).astimezone(timezone.utc)
            now_utc = datetime.now(timezone.utc)
            overlaps = any(
                _parse_iso(r['start_at']) < end and (_parse_iso(r['end_at']) if r['end_at'] else now_utc) > start
                for r in db.execute('SELECT start_at, end_at FROM clinic_sessions WHERE user_id = ?', (uid,)).fetchall()
            ) if uid in staff else False
            if uid not in staff:
                flash("That person isn't on an office rate.", 'warning')
            elif end <= start:
                flash('The end time must be after the start time.', 'warning')
            elif end > now_utc:
                flash('That session ends in the future - use the Start/Stop switch for live clinic time.', 'warning')
            elif (end - start) > timedelta(hours=16):
                flash('A single session can be at most 16 hours.', 'warning')
            elif overlaps:
                flash('That overlaps another clinic session for the same person.', 'warning')
            else:
                cur = db.execute(
                    'INSERT INTO clinic_sessions (user_id, start_at, started_by_id) VALUES (?, ?, ?)',
                    (uid, start.isoformat(), session['user_id']),
                )
                s = db.execute('SELECT * FROM clinic_sessions WHERE id = ?', (cur.lastrowid,)).fetchone()
                mins = _close_clinic_session(db, s, end, session['user_id'])
                db.commit()
                flash(f"Added {staff[uid]['display_name']}: {int(mins // 60)}h {int(mins % 60):02d}m at the office rate.", 'success')
        return redirect(url_for('clinic_sessions_page'))

    rows = []
    for r in db.execute(
        "SELECT cs.*, u.display_name, p.amount, p.payroll_run_id FROM clinic_sessions cs "
        "JOIN users u ON u.id = cs.user_id LEFT JOIN payments p ON p.id = cs.payment_id "
        "ORDER BY cs.start_at DESC LIMIT 60"
    ).fetchall():
        start = _parse_iso(r['start_at']).astimezone(SYDNEY_TZ)
        end = _parse_iso(r['end_at']).astimezone(SYDNEY_TZ) if r['end_at'] else None
        mins = ((end or datetime.now(SYDNEY_TZ)) - start).total_seconds() / 60.0
        rows.append({
            'id': r['id'], 'name': r['display_name'], 'day': start.strftime('%a %d %b %Y'),
            'start': start.strftime('%I:%M %p').lstrip('0').lower(),
            'end': end.strftime('%I:%M %p').lstrip('0').lower() if end else None,
            'duration': f'{int(mins // 60)}h {int(mins % 60):02d}m',
            'amount': r['amount'], 'paid': bool(r['payroll_run_id']),
        })
    return render_template('clinic_sessions.html', rows=rows, staff=list(staff.values()),
                           today=datetime.now(SYDNEY_TZ).date().isoformat())


# ---------- admin ----------
# (Needs Dr Tu used to be a separate page; forwarded tasks now just land in the
# doctor's own "My tasks" box like any other hand-off, so it's gone.)


# ---------- pay slips (fortnightly, Sunday to Saturday, Sydney time) ----------
# A pay slip is a fortnight's worth of one person's payments. Unpaid slips are
# worked out on the fly from payments that haven't been paid yet - nothing is
# stored until someone clicks Paid, which files a payroll_runs row (the filed
# slip) and links that fortnight's payments to it.

SYDNEY_TZ = ZoneInfo('Australia/Sydney')
ON_DUTY_REASONS = ('office_time',)   # in-office time; everything else is off-site
DEFAULT_PAY_PERIOD_ANCHOR = '2026-09-27'   # a Sunday that starts a fortnight


def _pay_period_anchor():
    try:
        return date.fromisoformat(cfg('payperiod_anchor', DEFAULT_PAY_PERIOD_ANCHOR))
    except ValueError:
        return date.fromisoformat(DEFAULT_PAY_PERIOD_ANCHOR)


def _local_date(created_at):
    dt = datetime.fromisoformat(created_at)
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(SYDNEY_TZ).date()


def _period_for(day, anchor):
    """The fortnight (Sunday .. following-following Saturday) containing day."""
    start = anchor + timedelta(days=14 * ((day - anchor).days // 14))
    return start, start + timedelta(days=13)


def _first_tuesday_after(day):
    ahead = (1 - day.weekday()) % 7
    return day + timedelta(days=ahead or 7)


def _fmt_day(day):
    return f'{day.strftime("%a")} {day.day} {day.strftime("%b %Y")}'


def _fmt_hm(minutes):
    total = int(round(minutes or 0))
    return f'{total // 60}:{total % 60:02d}'


def _slip_totals(entries):
    off_min = off_amt = on_min = on_amt = 0.0
    for e in entries:
        if e['reason'] in ON_DUTY_REASONS:
            on_min += e['minutes'] or 0
            on_amt += e['amount']
        else:
            off_min += e['minutes'] or 0
            off_amt += e['amount']
    return {
        'off_min': off_min, 'off_amt': round(off_amt, 2),
        'on_min': on_min, 'on_amt': round(on_amt, 2),
        'total': round(off_amt + on_amt, 2),
    }


def _employer_details():
    return (cfg('payslip_business_name') or 'Shore Gastroenterology', cfg('payslip_abn') or '')


def _unpaid_slips(db, user_id):
    """One slip per fortnight that has unpaid entries, oldest first."""
    anchor = _pay_period_anchor()
    today = datetime.now(SYDNEY_TZ).date()
    groups = {}
    for r in db.execute(
        'SELECT * FROM payments WHERE user_id = ? AND payroll_run_id IS NULL ORDER BY created_at',
        (user_id,),
    ).fetchall():
        start, _ = _period_for(_local_date(r['created_at']), anchor)
        groups.setdefault(start, []).append(r)
    slips = []
    for start in sorted(groups):
        end = start + timedelta(days=13)
        slips.append({
            'paid': False,
            'user_id': user_id,
            'period_start': start,
            'period_end': end,
            'entries': groups[start],
            'is_open': end >= today,
            'default_pay_date': _first_tuesday_after(end),
            'supplementary': bool(db.execute(
                'SELECT 1 FROM payroll_runs WHERE user_id = ? AND period_start = ?',
                (user_id, start.isoformat()),
            ).fetchone()),
            **_slip_totals(groups[start]),
        })
    return slips


def _paid_slip(db, run):
    """A filed slip, built from its payroll run and the payments linked to it.
    Runs filed before pay slips existed have no employer snapshot or pay date,
    so those fall back to today's settings."""
    entries = db.execute(
        'SELECT * FROM payments WHERE payroll_run_id = ? ORDER BY created_at', (run['id'],)
    ).fetchall()
    name, abn = _employer_details()
    return {
        'paid': True,
        'run': run,
        'user_id': run['user_id'],
        'period_start': date.fromisoformat(run['period_start'][:10]),
        'period_end': date.fromisoformat(run['period_end'][:10]),
        'entries': entries,
        'pay_date': date.fromisoformat(run['pay_date']) if run['pay_date'] else None,
        'paid_at': run['paid_at'],
        'employer_name': run['employer_name'] or name,
        'employer_abn': run['employer_abn'] or abn,
        'worker_abn': run['worker_abn'],
        **_slip_totals(entries),
    }


def _slip_header_details(db, slip):
    """Fills in who a slip is for and who it's from, ready to display/print."""
    user = db.execute('SELECT * FROM users WHERE id = ?', (slip['user_id'],)).fetchone()
    slip['user'] = user
    if not slip['paid']:
        name, abn = _employer_details()
        slip['employer_name'], slip['employer_abn'] = name, abn
        slip['worker_abn'] = user['abn'] if user else None
        slip['pay_date'] = slip['default_pay_date']
    slip['slip_no'] = f"PS-{slip['run']['id']:05d}" if slip['paid'] else 'DRAFT'
    return slip


def _effective_rate(amount, minutes):
    return amount / (minutes / 60.0) if minutes else None


def _build_payslip_pdf(slip):
    def safe(text):
        return str(text).encode('latin-1', errors='replace').decode('latin-1')

    pdf = FPDF(format='A4')
    pdf.set_margins(15, 15, 15)
    pdf.set_auto_page_break(auto=True, margin=18)
    pdf.add_page()

    pdf.set_fill_color(33, 37, 41)
    pdf.rect(0, 0, 210, 32, 'F')
    pdf.set_text_color(255, 255, 255)
    pdf.set_xy(15, 9)
    pdf.set_font('Helvetica', 'B', 22)
    pdf.cell(90, 10, 'PAY SLIP')
    pdf.set_font('Helvetica', 'B', 13)
    pdf.cell(90, 7, safe(slip['employer_name']), align='R', new_x='LMARGIN', new_y='NEXT')
    pdf.set_x(105)
    pdf.set_font('Helvetica', 'B', 15)
    abn_text = f"ABN {slip['employer_abn']}" if slip['employer_abn'] else 'ABN not set'
    pdf.cell(90, 8, safe(abn_text), align='R')
    pdf.set_text_color(0, 0, 0)

    pdf.set_xy(15, 40)
    pdf.set_font('Helvetica', 'B', 9)
    pdf.set_text_color(110, 117, 124)
    pdf.cell(90, 5, 'EMPLOYEE')
    pdf.cell(90, 5, 'PAY DETAILS', new_x='LMARGIN', new_y='NEXT')
    pdf.set_text_color(0, 0, 0)
    pdf.set_font('Helvetica', 'B', 13)
    pdf.cell(90, 7, safe(slip['user']['display_name'] if slip['user'] else ''))
    pdf.set_font('Helvetica', '', 10)
    period_text = f"Pay period: {_fmt_day(slip['period_start'])} to {_fmt_day(slip['period_end'])}"
    pdf.cell(90, 7, safe(period_text), new_x='LMARGIN', new_y='NEXT')
    worker_line = f"ABN {slip['worker_abn']}" if slip.get('worker_abn') else ''
    pdf.cell(90, 6, safe(worker_line))
    pay_date_text = _fmt_day(slip['pay_date']) if slip.get('pay_date') else 'To be confirmed'
    pdf.cell(90, 6, safe(f'Pay date: {pay_date_text}'), new_x='LMARGIN', new_y='NEXT')
    pdf.cell(90, 6, '')
    status = 'PAID' if slip['paid'] else 'NOT YET PAID (draft)'
    pdf.cell(90, 6, safe(f"Slip no: {slip['slip_no']}   Status: {status}"), new_x='LMARGIN', new_y='NEXT')
    pdf.ln(6)

    pdf.set_fill_color(233, 236, 239)
    pdf.set_font('Helvetica', 'B', 10)
    for width, label, align in ((80, 'Description', 'L'), (25, 'Minutes', 'R'), (25, 'Hours', 'R'),
                                 (25, 'Rate / hr', 'R'), (25, 'Amount', 'R')):
        pdf.cell(width, 8, label, border=1, align=align, fill=True)
    pdf.ln(8)
    pdf.set_font('Helvetica', '', 10)
    for label, minutes, amount in (('Off-site work (off-office support)', slip['off_min'], slip['off_amt']),
                                    ('On duty work (in office)', slip['on_min'], slip['on_amt'])):
        rate = _effective_rate(amount, minutes)
        pdf.cell(80, 8, label, border=1)
        pdf.cell(25, 8, f'{minutes:.0f}', border=1, align='R')
        pdf.cell(25, 8, _fmt_hm(minutes), border=1, align='R')
        pdf.cell(25, 8, f'${rate:.2f}' if rate else '-', border=1, align='R')
        pdf.cell(25, 8, f'${amount:.2f}', border=1, align='R')
        pdf.ln(8)
    pdf.set_font('Helvetica', 'B', 11)
    pdf.cell(130, 9, 'TOTAL PAYABLE', border=1, align='R', fill=True)
    pdf.cell(50, 9, f"${slip['total']:.2f}", border=1, align='R', fill=True)
    pdf.ln(14)

    pdf.set_font('Helvetica', 'B', 11)
    pdf.cell(0, 7, 'Work log', new_x='LMARGIN', new_y='NEXT')
    pdf.set_font('Helvetica', 'B', 9)
    for width, label, align in ((35, 'Date', 'L'), (85, 'Type', 'L'), (30, 'Minutes', 'R'), (30, 'Amount', 'R')):
        pdf.cell(width, 6, label, border=1, align=align, fill=True)
    pdf.ln(6)
    pdf.set_font('Helvetica', '', 9)
    if not slip['entries']:
        pdf.cell(180, 6, 'No entries.', border=1, new_x='LMARGIN', new_y='NEXT')
    for e in slip['entries']:
        kind = 'On duty (in office)' if e['reason'] in ON_DUTY_REASONS else 'Off-site'
        pdf.cell(35, 6, _fmt_day(_local_date(e['created_at'])), border=1)
        pdf.cell(85, 6, kind, border=1)
        pdf.cell(30, 6, f"{e['minutes']:.0f}" if e['minutes'] else '-', border=1, align='R')
        pdf.cell(30, 6, f"${e['amount']:.2f}", border=1, align='R')
        pdf.ln(6)

    pdf.ln(6)
    pdf.set_font('Helvetica', '', 8)
    pdf.set_text_color(110, 117, 124)
    generated = datetime.now(SYDNEY_TZ).strftime('%d %b %Y %H:%M')
    pdf.cell(0, 5, safe(f"Generated {generated} (Sydney time). Period runs Sunday 12:00am to Saturday 11:59pm."))
    return bytes(pdf.output())


@app.route('/admin/payroll', methods=['GET', 'POST'])
@payroll_access_required
def payroll():
    db = get_db()
    is_payroll_only = bool(session.get('payroll_only'))
    if request.method == 'POST':
        action = request.form.get('action', '')

        if action == 'mark_slip_paid':
            try:
                user_id = int(request.form.get('user_id', ''))
                period_start = date.fromisoformat(request.form.get('period', ''))
            except ValueError:
                flash('That pay slip could not be found.', 'warning')
                return redirect(url_for('payroll'))
            slip = next((sl for sl in _unpaid_slips(db, user_id) if sl['period_start'] == period_start), None)
            if not slip:
                flash('Nothing unpaid in that fortnight - it may already have been paid.', 'warning')
                return redirect(url_for('payroll'))
            try:
                pay_date = date.fromisoformat(request.form.get('pay_date', ''))
            except ValueError:
                pay_date = slip['default_pay_date']
            user = db.execute('SELECT * FROM users WHERE id = ?', (user_id,)).fetchone()
            employer_name, employer_abn = _employer_details()
            cur = db.execute(
                'INSERT INTO payroll_runs (user_id, period_start, period_end, total_amount, paid_at, '
                'pay_date, employer_name, employer_abn, worker_abn) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)',
                (user_id, slip['period_start'].isoformat(), slip['period_end'].isoformat(), slip['total'],
                 datetime.now(timezone.utc).isoformat(), pay_date.isoformat(), employer_name,
                 employer_abn, user['abn'] if user else None),
            )
            run_id = cur.lastrowid
            ids = [e['id'] for e in slip['entries']]
            db.execute(
                'UPDATE payments SET payroll_run_id = ? WHERE payroll_run_id IS NULL AND id IN ({})'.format(
                    ','.join('?' * len(ids))),
                [run_id] + ids,
            )
            db.commit()
            flash(f"Paid and filed: {user['display_name']}, {_fmt_day(slip['period_start'])} to "
                  f"{_fmt_day(slip['period_end'])}, ${slip['total']:.2f}.", 'success')
            return redirect(url_for('payroll_slip_run', run_id=run_id))

        elif action == 'adjust_payment' and not is_payroll_only:
            payment_id = request.form.get('payment_id')
            new_amount = request.form.get('amount', '').strip()
            try:
                new_amount = round(float(new_amount), 2)
            except ValueError:
                flash('Amount needs to be a number.', 'danger')
                return redirect(url_for('payroll'))
            payment = db.execute(
                'SELECT * FROM payments WHERE id = ? AND payroll_run_id IS NULL', (payment_id,)
            ).fetchone()
            if not payment:
                flash('Could not find that entry - it may already be paid.', 'warning')
            else:
                db.execute('UPDATE payments SET amount = ? WHERE id = ?', (new_amount, payment_id))
                db.commit()
                flash(f'Adjusted entry to ${new_amount:.2f}.', 'success')

        elif action == 'delete_payment' and not is_payroll_only:
            payment_id = request.form.get('payment_id')
            deleted = db.execute(
                'DELETE FROM payments WHERE id = ? AND payroll_run_id IS NULL', (payment_id,)
            )
            db.commit()
            if deleted.rowcount:
                flash('Entry removed.', 'success')
            else:
                flash('Could not find that entry - it may already be paid.', 'warning')

        elif action == 'update_rates' and not is_payroll_only:
            user_id = request.form.get('user_id')
            off_office_rate = request.form.get('off_office_rate', '').strip()
            office_hourly_rate = request.form.get('office_hourly_rate', '').strip()
            off_office_rate_val = float(off_office_rate) if off_office_rate else None
            office_hourly_rate_val = float(office_hourly_rate) if office_hourly_rate else None
            db.execute(
                'UPDATE users SET hourly_rate = ?, clinic_hourly_rate = ?, office_hourly_rate = ? WHERE id = ?',
                (off_office_rate_val, off_office_rate_val, office_hourly_rate_val, user_id),
            )
            db.commit()
            flash('Rates updated.', 'success')

        elif is_payroll_only and action in ('adjust_payment', 'delete_payment', 'update_rates'):
            flash('The Payroll login can view, export, and mark paid - only Dr Tu or Sally can adjust '
                  'amounts, remove entries, or change pay rates.', 'warning')

        return redirect(url_for('payroll'))

    payees = db.execute(
        "SELECT * FROM users WHERE (hourly_rate IS NOT NULL OR clinic_hourly_rate IS NOT NULL "
        "OR office_hourly_rate IS NOT NULL) AND active = 1"
    ).fetchall()
    totals = []
    for u in payees:
        row = db.execute(
            "SELECT COALESCE(SUM(amount), 0) AS total, COALESCE(SUM(minutes), 0) AS minutes, "
            "COUNT(*) AS n FROM payments WHERE user_id = ? AND payroll_run_id IS NULL",
            (u['id'],),
        ).fetchone()
        entries = db.execute(
            "SELECT * FROM payments WHERE user_id = ? AND payroll_run_id IS NULL ORDER BY created_at DESC",
            (u['id'],),
        ).fetchall()
        totals.append({
            'user': u,
            'total': row['total'],
            'minutes': row['minutes'],
            'count': row['n'],
            'entries': entries,
            'slips': _unpaid_slips(db, u['id']),
        })

    period_from = request.args.get('from', '').strip()
    period_to = request.args.get('to', '').strip()
    history_query = (
        "SELECT r.*, u.display_name FROM payroll_runs r JOIN users u ON u.id = r.user_id WHERE 1=1"
    )
    history_params = []
    if period_from:
        history_query += " AND r.paid_at >= ?"
        history_params.append(period_from)
    if period_to:
        history_query += " AND r.paid_at <= ?"
        history_params.append(period_to + 'T23:59:59')
    history_query += " ORDER BY r.paid_at DESC LIMIT 200"
    history = db.execute(history_query, history_params).fetchall()

    return render_template('payroll.html', totals=totals, history=history, is_payroll_only=is_payroll_only,
                            period_from=period_from, period_to=period_to,
                            abn_missing=not cfg('payslip_abn'), fmt_day=_fmt_day, fmt_hm=_fmt_hm)


def _slip_from_request(db):
    """Resolves ?run_id=N (a filed slip) or ?user_id=N&period=YYYY-MM-DD (an
    unpaid one) to a ready-to-show slip, or None."""
    run_id = request.args.get('run_id', type=int)
    if run_id:
        run = db.execute('SELECT * FROM payroll_runs WHERE id = ?', (run_id,)).fetchone()
        return _slip_header_details(db, _paid_slip(db, run)) if run else None
    user_id = request.args.get('user_id', type=int)
    try:
        period_start = date.fromisoformat(request.args.get('period', ''))
    except ValueError:
        return None
    slip = next((sl for sl in _unpaid_slips(db, user_id) if sl['period_start'] == period_start), None)         if user_id else None
    return _slip_header_details(db, slip) if slip else None


def _slip_access_ok(slip):
    """Admins and the Payroll login can open any slip. Anyone else (Warren,
    Rosie) can only open their own slips, and only once they've been paid and
    filed - never a draft."""
    if session.get('payroll_only') or session.get('role') == 'admin':
        return True
    return bool(slip['paid'] and session.get('user_id') == slip['user_id'])


def _slips_home():
    return url_for('payroll') if (session.get('payroll_only') or session.get('role') == 'admin')         else url_for('my_pay_slips')


@app.route('/admin/payroll/slip')
def payroll_slip():
    db = get_db()
    slip = _slip_from_request(db)
    if not slip or not _slip_access_ok(slip):
        flash('That pay slip could not be found - it may already have been paid.', 'warning')
        return redirect(_slips_home())
    return render_template('payslip.html', slip=slip, is_payroll_only=bool(session.get('payroll_only')),
                            is_admin_view=bool(session.get('payroll_only') or session.get('role') == 'admin'),
                            back_url=_slips_home(),
                            fmt_day=_fmt_day, fmt_hm=_fmt_hm, local_date=_local_date,
                            on_duty_reasons=ON_DUTY_REASONS, effective_rate=_effective_rate)


@app.route('/admin/payroll/slip/<int:run_id>')
def payroll_slip_run(run_id):
    return redirect(url_for('payroll_slip', run_id=run_id))


@app.route('/admin/payroll/slip.pdf')
def payroll_slip_pdf():
    """?download=1 saves the file; otherwise it opens in the browser."""
    db = get_db()
    slip = _slip_from_request(db)
    if not slip or not _slip_access_ok(slip):
        flash('That pay slip could not be found.', 'warning')
        return redirect(_slips_home())
    who = re.sub(r'[^A-Za-z0-9]+', '_', slip['user']['display_name']).strip('_') if slip['user'] else 'staff'
    filename = f"Payslip_{who}_{slip['period_start'].isoformat()}_to_{slip['period_end'].isoformat()}.pdf"
    if not slip['paid']:
        filename = filename.replace('Payslip_', 'DRAFT_Payslip_', 1)
    disposition = 'attachment' if request.args.get('download') else 'inline'
    return Response(_build_payslip_pdf(slip), mimetype='application/pdf',
                     headers={'Content-Disposition': f'{disposition}; filename="{filename}"'})


@app.route('/my-pay-slips')
def my_pay_slips():
    """Warren/Rosie's own filed pay slips - nobody else's."""
    user = current_user()
    if not user:
        return redirect(url_for('payroll'))
    runs = get_db().execute(
        'SELECT * FROM payroll_runs WHERE user_id = ? ORDER BY period_start DESC', (user['id'],)
    ).fetchall()
    return render_template('my_pay_slips.html', runs=runs, fmt_day=_fmt_day)


PAYMENT_REASON_LABELS = {
    'time': 'Task work',
    'phone_time': 'Off-office support hours',
    'clinic_time': 'Off-office support hours',
    'office_time': 'Office hours',
}


def _generate_payroll_pdf(period_from, period_to, target_user_id=None):
    """With a date range: a report of already-paid runs in that window (what
    an accountant needs for reconciliation/reporting). With no range: a
    snapshot of what's currently owed but not yet paid."""
    db = sqlite3.connect(str(DB_PATH))
    db.row_factory = sqlite3.Row
    try:
        sections = []
        if period_from or period_to:
            title_period = f"Paid runs: {period_from or 'earliest'} to {period_to or 'latest'}"
            query = (
                "SELECT r.*, u.display_name FROM payroll_runs r JOIN users u ON u.id = r.user_id WHERE 1=1"
            )
            params = []
            if target_user_id:
                query += " AND r.user_id = ?"
                params.append(target_user_id)
            if period_from:
                query += " AND r.paid_at >= ?"
                params.append(period_from)
            if period_to:
                query += " AND r.paid_at <= ?"
                params.append(period_to + 'T23:59:59')
            query += " ORDER BY u.display_name, r.paid_at"
            for run in db.execute(query, params).fetchall():
                entries = db.execute(
                    "SELECT * FROM payments WHERE payroll_run_id = ? ORDER BY created_at", (run['id'],)
                ).fetchall()
                sections.append({
                    'label': f"{run['display_name']} - paid {run['paid_at'][:10]}",
                    'entries': entries,
                    'total': run['total_amount'],
                })
        else:
            title_period = f"Current unpaid summary - as of {datetime.now(timezone.utc).strftime('%Y-%m-%d')}"
            query = (
                "SELECT id, display_name FROM users WHERE active = 1 AND (hourly_rate IS NOT NULL "
                "OR clinic_hourly_rate IS NOT NULL OR office_hourly_rate IS NOT NULL)"
            )
            params = []
            if target_user_id:
                query += " AND id = ?"
                params.append(target_user_id)
            query += " ORDER BY display_name"
            for u in db.execute(query, params).fetchall():
                entries = db.execute(
                    "SELECT * FROM payments WHERE user_id = ? AND payroll_run_id IS NULL ORDER BY created_at",
                    (u['id'],),
                ).fetchall()
                sections.append({
                    'label': u['display_name'],
                    'entries': entries,
                    'total': sum(e['amount'] for e in entries),
                })
    finally:
        db.close()

    def pdf_safe(text):
        """FPDF's core fonts only support latin-1 - replace anything outside
        that range rather than crashing the export over an unexpected
        character in a name or note."""
        return str(text).encode('latin-1', errors='replace').decode('latin-1')

    pdf = FPDF()
    pdf.set_auto_page_break(auto=True, margin=15)
    pdf.add_page()
    pdf.set_font('Helvetica', 'B', 16)
    pdf.cell(0, 10, 'Shore Gastroenterology - Payroll Report', new_x='LMARGIN', new_y='NEXT')
    pdf.set_font('Helvetica', '', 11)
    pdf.cell(0, 8, title_period, new_x='LMARGIN', new_y='NEXT')
    pdf.ln(4)

    grand_total = 0.0
    for section in sections:
        pdf.set_font('Helvetica', 'B', 13)
        pdf.cell(0, 8, pdf_safe(section['label']), new_x='LMARGIN', new_y='NEXT')
        pdf.set_font('Helvetica', 'B', 9)
        pdf.cell(35, 6, 'Date', border=1)
        pdf.cell(65, 6, 'Type', border=1)
        pdf.cell(25, 6, 'Minutes', border=1)
        pdf.cell(30, 6, 'Amount', border=1, new_x='LMARGIN', new_y='NEXT')
        pdf.set_font('Helvetica', '', 9)
        if not section['entries']:
            pdf.cell(155, 6, 'No entries.', border=1, new_x='LMARGIN', new_y='NEXT')
        for e in section['entries']:
            pdf.cell(35, 6, e['created_at'][:10], border=1)
            pdf.cell(65, 6, pdf_safe(PAYMENT_REASON_LABELS.get(e['reason'], e['reason'] or 'Task work')), border=1)
            pdf.cell(25, 6, f"{e['minutes']:.0f}" if e['minutes'] else '-', border=1)
            pdf.cell(30, 6, f"${e['amount']:.2f}", border=1, new_x='LMARGIN', new_y='NEXT')
        pdf.set_font('Helvetica', 'B', 10)
        pdf.cell(125, 7, '')
        pdf.cell(30, 7, f"${section['total']:.2f}", border='T', new_x='LMARGIN', new_y='NEXT')
        pdf.ln(6)
        grand_total += section['total']

    pdf.set_font('Helvetica', 'B', 12)
    pdf.cell(0, 8, f'Grand total: ${grand_total:.2f}', new_x='LMARGIN', new_y='NEXT')
    return bytes(pdf.output())


@app.route('/admin/payroll/export.pdf')
@payroll_access_required
def payroll_export_pdf():
    period_from = request.args.get('from', '').strip()
    period_to = request.args.get('to', '').strip()
    target_user_id = request.args.get('user_id', '').strip() or None
    pdf_bytes = _generate_payroll_pdf(period_from, period_to, target_user_id)
    filename = f"payroll_{period_from or 'unpaid'}_to_{period_to or 'now'}.pdf".replace('/', '-')
    return Response(pdf_bytes, mimetype='application/pdf',
                     headers={'Content-Disposition': f'attachment; filename="{filename}"'})


@app.route('/admin/users', methods=['GET', 'POST'])
@admin_required
def admin_users():
    db = get_db()
    if request.method == 'POST':
        action = request.form.get('action')
        if action == 'create':
            display_name = request.form.get('display_name', '').strip()
            role = request.form.get('role', 'actioneer')
            off_office_rate = request.form.get('off_office_rate', '').strip()
            off_office_rate_val = float(off_office_rate) if off_office_rate else None
            office_rate = request.form.get('office_hourly_rate', '').strip()
            office_rate_val = float(office_rate) if office_rate else None
            phone = request.form.get('phone_number', '').strip()
            abn = request.form.get('abn', '').strip()
            if not display_name:
                flash('Display name is required.', 'danger')
            else:
                db.execute(
                    'INSERT INTO users (display_name, role, hourly_rate, clinic_hourly_rate, '
                    'office_hourly_rate, phone_number, abn) VALUES (?, ?, ?, ?, ?, ?, ?)',
                    (display_name, role, off_office_rate_val, off_office_rate_val, office_rate_val,
                     phone or None, abn or None),
                )
                db.commit()
                flash(f'Added {display_name}.', 'success')
        elif action == 'update':
            user_id = request.form.get('user_id')
            role = request.form.get('role', 'actioneer')
            off_office_rate = request.form.get('off_office_rate', '').strip()
            off_office_rate_val = float(off_office_rate) if off_office_rate else None
            office_rate = request.form.get('office_hourly_rate', '').strip()
            office_rate_val = float(office_rate) if office_rate else None
            phone = request.form.get('phone_number', '').strip()
            abn = request.form.get('abn', '').strip()
            active = 1 if request.form.get('active') == 'on' else 0
            is_doctor = 1 if request.form.get('is_doctor') == 'on' else 0
            if is_doctor:
                db.execute('UPDATE users SET is_doctor = 0 WHERE id != ?', (user_id,))
            db.execute(
                'UPDATE users SET role = ?, hourly_rate = ?, clinic_hourly_rate = ?, office_hourly_rate = ?, '
                'phone_number = ?, abn = ?, active = ?, is_doctor = ? WHERE id = ?',
                (role, off_office_rate_val, off_office_rate_val, office_rate_val, phone or None, abn or None,
                 active, is_doctor, user_id),
            )
            db.commit()
            flash('User updated.', 'success')
        return redirect(url_for('admin_users'))

    users = db.execute('SELECT * FROM users ORDER BY role, display_name').fetchall()
    return render_template('admin_users.html', users=users)


@app.route('/admin/email-templates', methods=['GET', 'POST'])
@admin_required
def email_templates_page():
    db = get_db()
    if request.method == 'POST':
        action = request.form.get('action')
        if action == 'create':
            name = request.form.get('name', '').strip()
            subject = request.form.get('subject', '').strip()
            body = request.form.get('body', '').strip()
            if not name or not subject or not body:
                flash('Fill in a name, subject, and body.', 'danger')
            else:
                db.execute(
                    'INSERT INTO email_templates (name, subject, body, created_at) VALUES (?, ?, ?, ?)',
                    (name, subject, body, datetime.now(timezone.utc).isoformat()),
                )
                db.commit()
                flash(f'Added template "{name}".', 'success')
        elif action == 'delete':
            db.execute('DELETE FROM email_templates WHERE id = ?', (request.form.get('template_id'),))
            db.commit()
            flash('Template deleted.', 'success')
        return redirect(url_for('email_templates_page'))

    templates = db.execute('SELECT * FROM email_templates ORDER BY name').fetchall()
    return render_template('email_templates.html', templates=templates)


@app.route('/admin/settings', methods=['GET', 'POST'])
@admin_required
def admin_settings():
    if request.method == 'POST':
        action = request.form.get('action')
        if action == 'save':
            set_cfg('gmail_address', request.form.get('gmail_address', '').strip())
            new_password = request.form.get('gmail_app_password', '').strip()
            if new_password:
                set_cfg('gmail_app_password', new_password)
            set_cfg('poll_interval_seconds', request.form.get('poll_interval_seconds', '90').strip())
            set_cfg('gmail_folder', request.form.get('gmail_folder', 'INBOX').strip() or 'INBOX')
            set_cfg('endoscopy_manager_url', request.form.get('endoscopy_manager_url', '').strip())
            set_cfg('practice_manager_url', request.form.get('practice_manager_url', '').strip())
            set_cfg('clicksend_username', request.form.get('clicksend_username', '').strip())
            new_api_key = request.form.get('clicksend_api_key', '').strip()
            if new_api_key:
                set_cfg('clicksend_api_key', new_api_key)
            set_cfg('sms_alpha_tag', request.form.get('sms_alpha_tag', '').strip() or 'CallbackMgr')
            set_cfg('patient_reply_email', request.form.get('patient_reply_email', '').strip())
            set_cfg('patient_sms_alpha_tag', request.form.get('patient_sms_alpha_tag', '').strip() or 'DrJeffreyTu')
            flash('Settings saved.', 'success')
        elif action == 'poll_now':
            count, error = poll_gmail()
            if error:
                flash(f'Poll failed: {error}', 'danger')
            else:
                flash(f'Poll complete: {count} new task(s) imported.', 'success')
        elif action == 'save_fax':
            set_cfg('fax_gmail_address', request.form.get('fax_gmail_address', '').strip())
            new_fax_password = request.form.get('fax_gmail_app_password', '').strip()
            if new_fax_password:
                set_cfg('fax_gmail_app_password', new_fax_password)
            set_cfg('fax_gmail_folder', request.form.get('fax_gmail_folder', 'INBOX').strip() or 'INBOX')
            flash('Fax settings saved.', 'success')
        elif action == 'poll_fax_now':
            count, error = poll_fax_inbox()
            if error:
                flash(f'Fax poll failed: {error}', 'danger')
            else:
                flash(f'Fax poll complete: {count} new fax(es) imported.', 'success')
        elif action == 'poll_referral_now':
            count, error = poll_referral_emails()
            if error:
                flash(f'Referral email poll failed: {error}', 'danger')
            else:
                flash(f'Referral email poll complete: {count} new document(s) imported.', 'success')
        elif action == 'save_stripe':
            fee = request.form.get('paid_qa_fee_aud', '').strip()
            try:
                fee_val = round(float(fee), 2) if fee else 25.0
            except ValueError:
                fee_val = 25.0
            set_cfg('paid_qa_fee_aud', str(fee_val))
            set_cfg('stripe_publishable_key', request.form.get('stripe_publishable_key', '').strip())
            new_secret_key = request.form.get('stripe_secret_key', '').strip()
            if new_secret_key:
                set_cfg('stripe_secret_key', new_secret_key)
            new_webhook_secret = request.form.get('stripe_webhook_secret', '').strip()
            if new_webhook_secret:
                set_cfg('stripe_webhook_secret', new_webhook_secret)
            flash('Paid Q&A settings saved.', 'success')
        elif action == 'save_ai':
            new_ai_key = request.form.get('anthropic_api_key', '').strip()
            if new_ai_key:
                set_cfg('anthropic_api_key', new_ai_key)
            flash('AI fax analysis settings saved.', 'success')
        elif action == 'change_shared_password':
            new_password = request.form.get('new_password', '')
            confirm = request.form.get('new_password_confirm', '')
            if not new_password or new_password != confirm:
                flash('Passwords must match and not be empty.', 'danger')
            else:
                set_cfg('shared_password_hash', generate_password_hash(new_password))
                flash('Shared login password updated.', 'success')
        elif action == 'save_payslip':
            set_cfg('payslip_business_name', request.form.get('payslip_business_name', '').strip())
            set_cfg('payslip_abn', request.form.get('payslip_abn', '').strip())
            raw_anchor = request.form.get('payperiod_anchor', '').strip()
            try:
                anchor_day = date.fromisoformat(raw_anchor)
            except ValueError:
                anchor_day = None
            if anchor_day is None or anchor_day.weekday() != 6:
                flash('Pay slip details saved, but the fortnight start date was not changed - it has to '
                      'be a Sunday.', 'warning')
            else:
                set_cfg('payperiod_anchor', anchor_day.isoformat())
                flash('Pay slip settings saved.', 'success')
        elif action == 'change_payroll_password':
            new_password = request.form.get('new_payroll_password', '')
            confirm = request.form.get('new_payroll_password_confirm', '')
            if not new_password or new_password != confirm:
                flash('Passwords must match and not be empty.', 'danger')
            else:
                set_cfg('payroll_password_hash', generate_password_hash(new_password))
                flash('Payroll login password set.', 'success')
        elif action == 'send_test_email':
            test_to = request.form.get('test_email_to', '').strip()
            if not test_to:
                flash('Enter an address to send the test to.', 'warning')
            else:
                error = _send_email(
                    test_to,
                    'Callback Manager — test email',
                    'This is a test email from Callback Manager, sent to confirm outgoing '
                    'email is working correctly. Safe to ignore or delete.',
                )
                if error:
                    flash(f'Test email failed: {error}', 'danger')
                else:
                    flash(f'Test email sent to {test_to} — check that it arrived.', 'success')
        elif action == 'seed_training_data':
            added = seed_training_patients()
            if added:
                flash(f'Added {added} training patient(s) to the Untouched queue.', 'success')
            else:
                flash('Training patients are already there — nothing new to add.', 'warning')
        elif action == 'send_test_sms':
            test_to = request.form.get('test_sms_to', '').strip()
            if not test_to:
                flash('Enter a phone number to send the test to.', 'warning')
            else:
                error = _send_sms(
                    test_to,
                    'Callback Manager test SMS - if you got this, urgent notifications work. Ignore.',
                    purpose='Test SMS',
                )
                if error:
                    flash(f'Test SMS failed: {error}', 'danger')
                else:
                    flash(f'Test SMS sent to {test_to} — check it arrived.', 'success')
        return redirect(url_for('admin_settings'))

    return render_template(
        'admin_settings.html',
        gmail_address=cfg('gmail_address', ''),
        has_password=bool(cfg('gmail_app_password')),
        poll_interval_seconds=cfg('poll_interval_seconds', '90'),
        gmail_folder=cfg('gmail_folder', 'INBOX'),
        endoscopy_manager_url=cfg('endoscopy_manager_url', ''),
        practice_manager_url=cfg('practice_manager_url', ''),
        clicksend_username=cfg('clicksend_username', ''),
        has_clicksend_key=bool(cfg('clicksend_api_key')),
        sms_alpha_tag=cfg('sms_alpha_tag', 'CallbackMgr'),
        patient_reply_email=cfg('patient_reply_email', ''),
        patient_sms_alpha_tag=cfg('patient_sms_alpha_tag', 'DrJeffreyTu'),
        fax_gmail_address=cfg('fax_gmail_address', ''),
        has_fax_password=bool(cfg('fax_gmail_app_password')),
        fax_gmail_folder=cfg('fax_gmail_folder', 'INBOX'),
        paid_qa_fee_aud=cfg('paid_qa_fee_aud', '25.00'),
        stripe_publishable_key=cfg('stripe_publishable_key', ''),
        has_stripe_secret_key=bool(cfg('stripe_secret_key')),
        has_stripe_webhook_secret=bool(cfg('stripe_webhook_secret')),
        has_anthropic_key=bool(cfg('anthropic_api_key')),
        has_payroll_password=bool(cfg('payroll_password_hash')),
        payslip_business_name=cfg('payslip_business_name', 'Shore Gastroenterology'),
        payslip_abn=cfg('payslip_abn', ''),
        payperiod_anchor=_pay_period_anchor().isoformat(),
    )


# ---------- training data ----------

TRAINING_PATIENTS = [
    ('TEST Patient - Nausea After Prep', '+61400000401',
     'Patient took the bowel prep solution last night and is now experiencing nausea, dizziness, '
     'and stomach cramps. She is worried this is not normal and wants a clinician to call her back today.',
     'Mater Hospital', '<training-nausea@example.com>'),
    (None, '+61400000402',
     'AI phone system booked a Colonoscopy appointment for Thursday 20 August 2026 at Dee Why '
     'Endoscopy. No patient name or email captured. Please call to confirm the booking details, '
     "obtain the patient's email address, and send them the clinic confirmation letter.",
     'Dee Why Endoscopy', '<training-ai-booking@example.com>'),
    ('TEST Patient - Bowel Prep Request', '+61400000403',
     'Patient is asking for the bowel prep instructions to be emailed to her ahead of her '
     'upcoming colonoscopy. She does not have a copy and would like it sent as soon as possible.',
     'Dee Why Endoscopy', '<training-bowel-prep@example.com>'),
    ('TEST Patient - Reschedule Request', '+61400000404',
     'Patient needs to reschedule her colonoscopy next Tuesday - she has a work conflict and is '
     'asking for the next available date, preferably a Friday.',
     'Dee Why Endoscopy', '<training-reschedule@example.com>'),
    ('TEST Patient - Billing Question', '+61400000405',
     'Patient is asking how much out-of-pocket cost to expect for her upcoming colonoscopy and '
     'whether Medicare/private health will cover it.',
     'East Sydney Private Hospital', '<training-billing@example.com>'),
]


def seed_training_patients():
    """Insert the fixed set of training/demo patients into the Untouched queue.
    Safe to call repeatedly - duplicates are skipped via the unique message id."""
    db = get_db()
    now = datetime.now(timezone.utc).isoformat()
    added = 0
    for patient_name, phone, message, source_label, message_id in TRAINING_PATIENTS:
        try:
            db.execute(
                'INSERT INTO tasks (created_at, patient_name, phone_number, message_text, '
                'source_label, gmail_message_id, status) VALUES (?, ?, ?, ?, ?, ?, ?)',
                (now, patient_name, phone, message, source_label, message_id, 'open'),
            )
            added += 1
        except sqlite3.IntegrityError:
            continue
    db.commit()
    return added


# ---------- referral drop (manual task intake, for anything not from Solium) ----------

@app.route('/referral-drop', methods=['GET', 'POST'])
def referral_drop():
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can drop a referral in.', 'warning')
        return redirect(url_for('queue'))
    db = get_db()

    if request.method == 'POST':
        patient_name = request.form.get('patient_name', '').strip()
        phone_number = request.form.get('phone_number', '').strip()
        message_text = request.form.get('message_text', '').strip()
        assign_to = request.form.get('assign_to', '').strip()
        f = request.files.get('attachment')

        if not message_text:
            flash('Add at least a short description of what this is.', 'danger')
            return redirect(url_for('referral_drop'))

        now = datetime.now(timezone.utc).isoformat()
        claimed_by_id = int(assign_to) if assign_to else None
        cur = db.execute(
            'INSERT INTO tasks (created_at, patient_name, phone_number, message_text, source_label, '
            'status, claimed_by_id, claimed_at) VALUES (?, ?, ?, ?, ?, ?, ?, ?)',
            (now, patient_name or None, phone_number or None, message_text, 'Referral drop',
             'claimed' if claimed_by_id else 'open', claimed_by_id, now if claimed_by_id else None),
        )
        task_id = cur.lastrowid

        if f and f.filename:
            ext = os.path.splitext(f.filename)[1] or '.pdf'
            filename = f'{task_id}{ext}'
            f.save(str(REFERRAL_DIR / filename))
            db.execute('UPDATE tasks SET attachment_filename = ? WHERE id = ?', (filename, task_id))

        db.commit()
        if claimed_by_id:
            flash('Referral dropped in and assigned.', 'success')
        else:
            flash('Referral dropped into the Untouched pool.', 'success')
        return redirect(url_for('referral_drop'))

    targets = db.execute(
        "SELECT id, display_name FROM users WHERE active = 1 ORDER BY display_name"
    ).fetchall()
    return render_template('referral_drop.html', targets=targets)


@app.route('/referral-drop/<int:task_id>/attachment')
def view_referral_attachment(task_id):
    db = get_db()
    task = db.execute('SELECT attachment_filename FROM tasks WHERE id = ?', (task_id,)).fetchone()
    if not task or not task['attachment_filename']:
        flash('No attachment for that referral.', 'warning')
        return redirect(url_for('queue'))
    path = REFERRAL_DIR / task['attachment_filename']
    if not path.exists():
        flash('Attachment file is missing.', 'warning')
        return redirect(url_for('queue'))
    return send_file(str(path))


# ---------- fax inbox (VOIP.net fax-to-email triage) ----------

FAX_CATEGORIES = {
    'pathology': 'Pathology',
    'radiology': 'Radiology',
    'referral': 'Referral',
    'correspondence': 'Correspondence Letter',
}

FAX_AI_ACTION_LABELS = {
    'scope': 'Book scope directly',
    'consult': 'Suggest consult',
}


def _analyze_fax_with_ai(pdf_bytes):
    """Asks Claude to read the fax and suggest a filing category and patient
    name, and - for referrals - whether the letter reads as scope-appropriate
    (explicit endoscopy/colonoscopy/gastroscopy request, screening/surveillance/
    FOBT, or a symptom commonly booked straight to a procedure such as PR
    bleeding, dysphagia, or dyspepsia) or should go to a consult first
    (functional complaints like SIBO/IBS, a second-opinion request, or
    anything unclear). This is a suggestion for staff to act on, not an
    automatic booking."""
    api_key = cfg('anthropic_api_key')
    if not api_key:
        raise RuntimeError('Anthropic API key is not set - configure it under Settings first.')
    client = anthropic.Anthropic(api_key=api_key)
    pdf_b64 = base64.b64encode(pdf_bytes).decode('ascii')
    prompt = (
        'You are triaging an incoming fax for a gastroenterology practice (Dr Jeffrey Tu). '
        'Read the document and respond with ONLY a JSON object, no other text, with these keys:\n'
        '"category": one of "pathology", "radiology", "referral", "correspondence", or "other" if you '
        'truly cannot tell.\n'
        '  Use "referral" ONLY when the letter is actually asking Dr Tu to see/treat/book the patient '
        '(a new referral, a request for an appointment, procedure, or opinion).\n'
        '  Use "correspondence" for anything else that is just FYI / does not require booking anything - '
        'e.g. a copy of a letter to another doctor, a discharge summary, a specialist-to-specialist '
        'update, results already covered elsewhere, or a "for your information" letter. When in doubt '
        'between referral and correspondence, ask: does this letter need a new appointment booked as a '
        'direct result of reading it? If no, it is correspondence, not a referral.\n'
        '"patient_name": the PATIENT\'s full name (not the referring GP, specialist, or letterhead '
        'owner) - check the whole document (salutation, "Re:" line, date-of-birth line, footer) '
        'before giving up. Only use null if it truly does not appear anywhere.\n'
        '"suggested_action": only relevant if category is "referral" - one of "scope" or "consult", '
        'else null.\n'
        '  Use "scope" if the referring GP explicitly requests endoscopy, colonoscopy, or gastroscopy, '
        'OR the letter is about screening, surveillance, or a positive FOBT, OR the presenting symptom '
        'is one commonly booked straight to a procedure (e.g. PR bleeding, dysphagia, dyspepsia).\n'
        '  Use "consult" if it is a functional complaint (e.g. SIBO, IBS), a request for a second '
        'opinion, or you are not confident a direct procedure booking is appropriate.\n'
        '"reasoning": one short sentence explaining the category/action choice'
    )
    response = client.messages.create(
        model='claude-sonnet-5',
        max_tokens=500,
        messages=[{
            'role': 'user',
            'content': [
                {'type': 'document', 'source': {'type': 'base64', 'media_type': 'application/pdf', 'data': pdf_b64}},
                {'type': 'text', 'text': prompt},
            ],
        }],
    )
    text = ''.join(block.text for block in response.content if block.type == 'text')
    match = re.search(r'\{.*\}', text, re.DOTALL)
    if not match:
        raise RuntimeError('Could not parse the AI response.')
    data = json.loads(match.group(0))
    category = data.get('category') if data.get('category') in FAX_CATEGORIES else None
    suggested_action = data.get('suggested_action') if data.get('suggested_action') in FAX_AI_ACTION_LABELS else None
    return {
        'category': category,
        'patient_name': (data.get('patient_name') or '').strip() or None,
        'suggested_action': suggested_action,
        'reasoning': (data.get('reasoning') or '').strip() or None,
    }


@app.route('/fax-inbox/<int:fax_id>/analyze', methods=['POST'])
def analyze_fax(fax_id):
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can analyse faxes.', 'warning')
        return redirect(url_for('queue'))
    db = get_db()
    fax = db.execute('SELECT * FROM fax_documents WHERE id = ?', (fax_id,)).fetchone()
    if not fax:
        flash('Fax not found.', 'warning')
        return redirect(url_for('fax_inbox_page'))
    pdf_path = FAX_DIR / fax['pdf_filename']
    if not pdf_path.exists():
        flash('Fax file is missing.', 'warning')
        return redirect(url_for('fax_inbox_page'))

    try:
        result = _analyze_fax_with_ai(pdf_path.read_bytes())
    except Exception as e:
        logger.exception('AI fax analysis failed')
        flash(f'AI analysis failed: {e}', 'danger')
        return redirect(url_for('fax_inbox_page'))

    now = datetime.now(timezone.utc).isoformat()
    db.execute(
        'UPDATE fax_documents SET ai_category = ?, ai_patient_name = ?, ai_suggested_action = ?, '
        'ai_reasoning = ?, ai_analyzed_at = ? WHERE id = ?',
        (result['category'], result['patient_name'], result['suggested_action'], result['reasoning'], now, fax_id),
    )
    db.commit()
    flash('AI analysis complete.', 'success')
    return redirect(url_for('fax_inbox_page'))


@app.route('/fax-inbox')
def fax_inbox_page():
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can access the fax inbox.', 'warning')
        return redirect(url_for('queue'))
    db = get_db()
    unfiled = db.execute(
        "SELECT * FROM fax_documents WHERE category IS NULL AND dismissed_at IS NULL ORDER BY received_at ASC"
    ).fetchall()
    recently_filed = db.execute(
        "SELECT * FROM fax_documents WHERE filed_at IS NOT NULL AND dismissed_at IS NULL "
        "ORDER BY filed_at DESC LIMIT 20"
    ).fetchall()
    targets = db.execute(
        "SELECT id, display_name FROM users WHERE active = 1 ORDER BY display_name"
    ).fetchall()
    return render_template('fax_inbox.html', faxes=unfiled, categories=FAX_CATEGORIES, targets=targets,
                            action_labels=FAX_AI_ACTION_LABELS, has_ai_key=bool(cfg('anthropic_api_key')),
                            recently_filed=recently_filed, ai_batch_size=AI_BATCH_SIZE)


@app.route('/fax-inbox/archive')
def fax_archive_page():
    """Everyone who logs in as a person can look documents up here (read-only
    for staff); only Dr Tu/Sally get the management controls."""
    is_full = session.get('role') in FULL_ACCESS_ROLES
    db = get_db()
    q = request.args.get('q', '').strip()
    cat = request.args.get('cat', '').strip()
    query = "SELECT * FROM fax_documents WHERE category IS NOT NULL AND dismissed_at IS NULL"
    params = []
    if cat in FAX_CATEGORIES:
        query += " AND category = ?"
        params.append(cat)
    if q:
        query += " AND patient_name LIKE ?"
        params.append(f'%{q}%')
    query += " ORDER BY filed_at DESC LIMIT 200"
    filed = db.execute(query, params).fetchall()
    missing_name_count = db.execute(
        "SELECT COUNT(*) AS n FROM fax_documents WHERE category IS NOT NULL AND dismissed_at IS NULL "
        "AND (patient_name IS NULL OR patient_name = '')"
    ).fetchone()['n']

    linked_task_ids = [f['linked_task_id'] for f in filed if f['linked_task_id']] if is_full else []
    task_info = {}
    if linked_task_ids:
        placeholders = ','.join('?' * len(linked_task_ids))
        for row in db.execute(
            f'SELECT t.id, t.status, u.display_name AS claimed_by_name FROM tasks t '
            f'LEFT JOIN users u ON u.id = t.claimed_by_id WHERE t.id IN ({placeholders})',
            linked_task_ids,
        ).fetchall():
            task_info[row['id']] = {'status': row['status'], 'claimed_by_name': row['claimed_by_name']}
    assign_targets = db.execute(
        "SELECT id, display_name FROM users WHERE active = 1 ORDER BY display_name"
    ).fetchall() if is_full else []

    return render_template('fax_archive.html', is_full=is_full, faxes=filed, categories=FAX_CATEGORIES, q=q, cat=cat,
                            missing_name_count=missing_name_count, has_ai_key=bool(cfg('anthropic_api_key')),
                            ai_batch_size=AI_BATCH_SIZE, task_info=task_info, assign_targets=assign_targets)


@app.route('/fax-inbox/<int:fax_id>/view')
def view_fax(fax_id):
    db = get_db()
    # Staff can open anything that has been filed (referral, radiology, pathology,
    # correspondence) - not the unfiled inbox, and not deleted documents.
    if session.get('role') in FULL_ACCESS_ROLES:
        fax = db.execute('SELECT pdf_filename FROM fax_documents WHERE id = ?', (fax_id,)).fetchone()
    else:
        fax = db.execute(
            'SELECT pdf_filename FROM fax_documents WHERE id = ? AND category IS NOT NULL AND dismissed_at IS NULL',
            (fax_id,)).fetchone()
    if not fax or not fax['pdf_filename']:
        flash('Fax not found.', 'warning')
        return redirect(url_for('fax_inbox_page'))
    path = FAX_DIR / fax['pdf_filename']
    if not path.exists():
        flash('Fax file is missing.', 'warning')
        return redirect(url_for('fax_inbox_page'))
    return send_file(str(path), mimetype='application/pdf')


@app.route('/fax-inbox/<int:fax_id>/delete', methods=['POST'])
def delete_fax(fax_id):
    """Removes a fax/email/task document from every list in the app - for
    junk that got caught by the broad email-attachment net, or a filed entry
    that was a mistake. This is a soft delete: the row (and its
    gmail_message_id, for email/fax-sourced ones) stays in the database so
    the poller never re-imports the same message again, even though it's
    gone from view everywhere. Does not touch any task it may have created
    (deleting the archive entry is independent of the callback task itself,
    which becomes eligible to be filed again)."""
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can delete documents.', 'warning')
        return redirect(url_for('fax_inbox_page'))
    db = get_db()
    fax = db.execute('SELECT * FROM fax_documents WHERE id = ?', (fax_id,)).fetchone()
    if not fax:
        flash('Document not found.', 'warning')
        return redirect(url_for('fax_inbox_page'))
    was_filed = fax['category'] is not None
    db.execute(
        'UPDATE fax_documents SET dismissed_at = ? WHERE id = ?',
        (datetime.now(timezone.utc).isoformat(), fax_id),
    )
    db.commit()
    flash('Document deleted.', 'success')
    return redirect(url_for('fax_archive_page') if was_filed else url_for('fax_inbox_page'))


def _file_fax_document(db, fax, category, patient_name, phone_number, notes, assign_to_id, filed_by_id):
    """Shared by manual filing (file_fax) and AI auto-filing (ai_file_fax).
    category must already be validated against FAX_CATEGORIES. Returns the
    linked_task_id (or None).

    If `fax` already has a linked_task_id (it was filed FROM an existing
    callback task, via file_task_referral/ai_file_task_referral), that link
    is preserved as-is and NO new task is created - the callback was already
    handled. A new task is only created for a fax/email referral that isn't
    already tied to one."""
    now = datetime.now(timezone.utc).isoformat()
    linked_task_id = fax['linked_task_id']

    if category == 'referral' and not linked_task_id:
        if fax['source'] == 'email':
            message = f'Referral from email (received from {fax["from_address"] or "unknown sender"}).'
        else:
            message = f'Referral from fax (received from {fax["from_number"] or "unknown number"}).'
        if notes:
            message += f' {notes}'
        cur = db.execute(
            'INSERT INTO tasks (created_at, patient_name, phone_number, message_text, source_label, '
            'status, claimed_by_id, claimed_at, attachment_filename) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)',
            (now, patient_name or None, phone_number or None, message,
             'Email referral' if fax['source'] == 'email' else 'Fax referral',
             'claimed' if assign_to_id else 'open', assign_to_id, now if assign_to_id else None,
             fax['pdf_filename']),
        )
        linked_task_id = cur.lastrowid
        # The task views its attachment via REFERRAL_DIR, so copy the PDF there under the new task's id.
        task_filename = f'{linked_task_id}.pdf'
        (REFERRAL_DIR / task_filename).write_bytes((FAX_DIR / fax['pdf_filename']).read_bytes())
        db.execute('UPDATE tasks SET attachment_filename = ? WHERE id = ?', (task_filename, linked_task_id))

    db.execute(
        'UPDATE fax_documents SET category = ?, patient_name = ?, notes = ?, filed_by_id = ?, '
        'filed_at = ?, linked_task_id = ? WHERE id = ?',
        (category, patient_name or None, notes or None, filed_by_id, now, linked_task_id, fax['id']),
    )
    return linked_task_id


@app.route('/fax-inbox/<int:fax_id>/file', methods=['POST'])
def file_fax(fax_id):
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can file faxes.', 'warning')
        return redirect(url_for('queue'))
    db = get_db()
    fax = db.execute('SELECT * FROM fax_documents WHERE id = ?', (fax_id,)).fetchone()
    if not fax:
        flash('Fax not found.', 'warning')
        return redirect(url_for('fax_inbox_page'))

    category = request.form.get('category', '')
    patient_name = request.form.get('patient_name', '').strip()
    notes = request.form.get('notes', '').strip()
    if category not in FAX_CATEGORIES:
        flash('Choose a category.', 'danger')
        return redirect(url_for('fax_inbox_page'))

    phone_number = request.form.get('phone_number', '').strip()
    assign_to = request.form.get('assign_to', '').strip()
    assign_to_id = int(assign_to) if assign_to else None

    _file_fax_document(db, fax, category, patient_name, phone_number, notes, assign_to_id, session['user_id'])
    db.commit()
    flash(f'Filed as {FAX_CATEGORIES[category]}.', 'success')
    return redirect(url_for('fax_inbox_page'))


AI_BATCH_SIZE = 8


def _ai_analyze_and_file_one(db, fax, filed_by_id):
    """Runs AI analysis on one unfiled fax_documents row and files it if
    possible - pathology/radiology/correspondence under that category with
    the patient name found, referral straight into a callback task. Does NOT
    commit - callers commit once per request (single item or a whole batch).
    Returns {'filed': bool, 'category': str|None, 'patient_name': str|None,
    'reason': str|None} - reason is set when filed is False, one of
    'file missing', 'api error', 'category unclear', 'no patient name found'."""
    pdf_path = FAX_DIR / fax['pdf_filename']
    if not pdf_path.exists():
        return {'filed': False, 'category': None, 'patient_name': None, 'reason': 'file missing'}

    try:
        result = _analyze_fax_with_ai(pdf_path.read_bytes())
    except Exception as e:
        logger.exception('AI auto-file failed for fax %s', fax['id'])
        return {'filed': False, 'category': None, 'patient_name': None, 'reason': str(e)}

    now = datetime.now(timezone.utc).isoformat()
    db.execute(
        'UPDATE fax_documents SET ai_category = ?, ai_patient_name = ?, ai_suggested_action = ?, '
        'ai_reasoning = ?, ai_analyzed_at = ? WHERE id = ?',
        (result['category'], result['patient_name'], result['suggested_action'], result['reasoning'], now, fax['id']),
    )

    if not result['category']:
        return {'filed': False, 'category': None, 'patient_name': None, 'reason': 'category unclear'}
    if not result['patient_name']:
        return {'filed': False, 'category': result['category'], 'patient_name': None, 'reason': 'no patient name found'}

    notes = FAX_AI_ACTION_LABELS.get(result['suggested_action'], '') if result['category'] == 'referral' else ''
    _file_fax_document(db, fax, result['category'], result['patient_name'], '', notes, None, filed_by_id)
    return {'filed': True, 'category': result['category'], 'patient_name': result['patient_name'], 'reason': None}


@app.route('/fax-inbox/<int:fax_id>/ai-file', methods=['POST'])
def ai_file_fax(fax_id):
    """AI reads the document and files it immediately. If it can't
    confidently tell what the document is, or can't find a patient name,
    nothing is filed and it's left for manual review."""
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can use AI filing.', 'warning')
        return redirect(url_for('fax_inbox_page'))
    db = get_db()
    fax = db.execute('SELECT * FROM fax_documents WHERE id = ?', (fax_id,)).fetchone()
    if not fax:
        flash('Fax not found.', 'warning')
        return redirect(url_for('fax_inbox_page'))

    outcome = _ai_analyze_and_file_one(db, fax, session['user_id'])
    db.commit()

    if outcome['filed']:
        flash(f"AI filed as {FAX_CATEGORIES[outcome['category']]} — {outcome['patient_name']}.", 'success')
    elif outcome['reason'] == 'file missing':
        flash('Fax file is missing.', 'warning')
    elif outcome['reason'] == 'category unclear':
        flash("AI couldn't confidently tell what this one is — file it manually below.", 'warning')
    elif outcome['reason'] == 'no patient name found':
        flash(f"AI thinks this is {FAX_CATEGORIES[outcome['category']]} but couldn't find a patient "
              "name on it — file it manually below so it's never filed under \"no name\".", 'warning')
    else:
        flash(f"AI could not read this one: {outcome['reason']}", 'danger')
    return redirect(url_for('fax_inbox_page'))


@app.route('/fax-inbox/ai-file-all', methods=['POST'])
def ai_file_all_fax():
    """Runs AI Action on the next batch of unfiled documents in one click,
    for when there's a big backlog - filing what it can and leaving the rest
    for manual review, same rules as the single-item AI Action."""
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can use AI filing.', 'warning')
        return redirect(url_for('fax_inbox_page'))
    if not cfg('anthropic_api_key'):
        flash('Set up the Anthropic API key under Settings first.', 'warning')
        return redirect(url_for('fax_inbox_page'))
    db = get_db()
    batch = db.execute(
        "SELECT * FROM fax_documents WHERE category IS NULL AND dismissed_at IS NULL "
        "ORDER BY received_at ASC LIMIT ?",
        (AI_BATCH_SIZE,),
    ).fetchall()
    if not batch:
        flash('Nothing unfiled to run AI on.', 'success')
        return redirect(url_for('fax_inbox_page'))

    filed = 0
    for fax in batch:
        outcome = _ai_analyze_and_file_one(db, fax, session['user_id'])
        if outcome['filed']:
            filed += 1
    db.commit()

    remaining = db.execute(
        "SELECT COUNT(*) AS n FROM fax_documents WHERE category IS NULL AND dismissed_at IS NULL"
    ).fetchone()['n']
    msg = f'AI ran on {len(batch)}: {filed} filed, {len(batch) - filed} left for manual review.'
    if remaining:
        msg += f' {remaining} still unfiled — click again for the next batch.'
    flash(msg, 'success')
    return redirect(url_for('fax_inbox_page'))


def _ai_fill_patient_name_one(db, fax):
    """Re-reads an already-filed document's PDF to find just the patient
    name, for entries that got filed with a blank one. Only ever updates
    patient_name (plus the ai_* fields for reference) - never touches the
    category or creates a task. Returns True if it found and set a name."""
    pdf_path = FAX_DIR / fax['pdf_filename']
    if not pdf_path.exists():
        return False
    try:
        result = _analyze_fax_with_ai(pdf_path.read_bytes())
    except Exception:
        logger.exception('AI name-fill failed for fax %s', fax['id'])
        return False
    now = datetime.now(timezone.utc).isoformat()
    db.execute(
        'UPDATE fax_documents SET ai_category = ?, ai_patient_name = ?, ai_suggested_action = ?, '
        'ai_reasoning = ?, ai_analyzed_at = ? WHERE id = ?',
        (result['category'], result['patient_name'], result['suggested_action'], result['reasoning'], now, fax['id']),
    )
    if not result['patient_name']:
        return False
    db.execute('UPDATE fax_documents SET patient_name = ? WHERE id = ?', (result['patient_name'], fax['id']))
    return True


@app.route('/fax-inbox/archive/fill-names', methods=['POST'])
def ai_fill_archive_names():
    """Bulk re-run AI on already-filed documents that are missing a patient
    name, so a referral isn't stuck filed under blank. Batched like the Fax
    Inbox's mass AI Action, for the same request-timeout reasons - repeat
    clicks work through the rest."""
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can use AI filing.', 'warning')
        return redirect(url_for('fax_archive_page'))
    if not cfg('anthropic_api_key'):
        flash('Set up the Anthropic API key under Settings first.', 'warning')
        return redirect(url_for('fax_archive_page'))
    db = get_db()
    batch = db.execute(
        "SELECT * FROM fax_documents WHERE category IS NOT NULL AND dismissed_at IS NULL "
        "AND (patient_name IS NULL OR patient_name = '') ORDER BY filed_at ASC LIMIT ?",
        (AI_BATCH_SIZE,),
    ).fetchall()
    if not batch:
        flash('Nothing missing a name.', 'success')
        return redirect(url_for('fax_archive_page'))

    found = 0
    for fax in batch:
        if _ai_fill_patient_name_one(db, fax):
            found += 1
    db.commit()

    remaining = db.execute(
        "SELECT COUNT(*) AS n FROM fax_documents WHERE category IS NOT NULL AND dismissed_at IS NULL "
        "AND (patient_name IS NULL OR patient_name = '')"
    ).fetchone()['n']
    msg = f'AI ran on {len(batch)}: found a name for {found}, {len(batch) - found} still blank.'
    if remaining:
        msg += f' {remaining} still missing a name — click again for the next batch.'
    flash(msg, 'success')
    return redirect(url_for('fax_archive_page'))


# ---------- paid Q&A / script requests (public-facing, Stripe) ----------
# Public flow: patient fills /ask -> Stripe Checkout authorises (not charges) their
# card -> /ask/success confirms -> request sits pending_review for Dr Tu/Sally.
# Internal flow: /paid-qa/<id>/answer captures the hold (actually charges) once
# answered; /paid-qa/<id>/decline releases the hold with no charge and creates a
# normal callback task instead.

PAID_QA_CLINICS = ['Mater Hospital', 'Northern Beaches Hospital']
PAID_QA_TYPES = {'question': 'Clinical question', 'script': 'Script request'}


def _paid_qa_fee_cents():
    try:
        return max(50, int(round(float(cfg('paid_qa_fee_aud', '25.00')) * 100)))
    except ValueError:
        return 2500


@app.route('/ask', methods=['GET', 'POST'])
def ask_form():
    fee = cfg('paid_qa_fee_aud', '25.00')
    if request.method == 'POST':
        patient_name = request.form.get('patient_name', '').strip()
        patient_mobile = request.form.get('patient_mobile', '').strip()
        patient_email = request.form.get('patient_email', '').strip()
        clinic_seen = request.form.get('clinic_seen', '').strip()
        request_type = request.form.get('request_type', '').strip()
        question_text = request.form.get('question_text', '').strip()
        consent = request.form.get('consent') == 'on'

        errors = []
        if not patient_name or not patient_mobile or not patient_email:
            errors.append('Please fill in your name, mobile, and email.')
        if clinic_seen not in PAID_QA_CLINICS:
            errors.append('This service is only for existing Shore Gastroenterology patients seen '
                           'at Mater Hospital or Northern Beaches Hospital.')
        if request_type not in PAID_QA_TYPES:
            errors.append('Choose whether this is a question or a script request.')
        if not question_text:
            errors.append('Please enter your question or script request.')
        if not consent:
            errors.append('You need to agree to the fee before continuing.')
        if not cfg('stripe_secret_key'):
            errors.append('This service is not available right now — please call the practice instead.')

        if errors:
            for e in errors:
                flash(e, 'danger')
            return render_template('ask.html', fee=fee, clinics=PAID_QA_CLINICS, types=PAID_QA_TYPES, form=request.form)

        db = get_db()
        now = datetime.now(timezone.utc).isoformat()
        amount_cents = _paid_qa_fee_cents()
        cur = db.execute(
            'INSERT INTO paid_questions (created_at, patient_name, patient_mobile, patient_email, '
            'clinic_seen, request_type, question_text, amount_cents, status) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)',
            (now, patient_name, patient_mobile, patient_email, clinic_seen, request_type,
             question_text, amount_cents, 'awaiting_payment'),
        )
        pq_id = cur.lastrowid
        db.commit()

        stripe.api_key = cfg('stripe_secret_key')
        try:
            checkout_session = stripe.checkout.Session.create(
                mode='payment',
                payment_method_types=['card'],
                line_items=[{
                    'price_data': {
                        'currency': 'aud',
                        'product_data': {'name': f'Shore Gastroenterology — {PAID_QA_TYPES[request_type]}'},
                        'unit_amount': amount_cents,
                    },
                    'quantity': 1,
                }],
                payment_intent_data={'capture_method': 'manual'},
                customer_email=patient_email,
                success_url=url_for('ask_success', _external=True) + '?session_id={CHECKOUT_SESSION_ID}',
                cancel_url=url_for('ask_form', _external=True),
                metadata={'paid_question_id': str(pq_id)},
            )
        except Exception as e:
            logger.exception('Stripe checkout session creation failed')
            flash(f'Could not start payment: {e}', 'danger')
            return render_template('ask.html', fee=fee, clinics=PAID_QA_CLINICS, types=PAID_QA_TYPES, form=request.form)

        db.execute(
            'UPDATE paid_questions SET stripe_checkout_session_id = ? WHERE id = ?',
            (checkout_session.id, pq_id),
        )
        db.commit()
        return redirect(checkout_session.url, code=303)

    return render_template('ask.html', fee=fee, clinics=PAID_QA_CLINICS, types=PAID_QA_TYPES, form={})


def _confirm_paid_question_payment(checkout_session_id):
    """Looks up the Stripe session; if the card was successfully authorised
    (payment_intent status requires_capture), marks the matching paid_questions
    row pending_review. Idempotent — safe to call from both the success redirect
    and the webhook."""
    db = get_db()
    row = db.execute(
        'SELECT * FROM paid_questions WHERE stripe_checkout_session_id = ?', (checkout_session_id,)
    ).fetchone()
    if not row or row['status'] != 'awaiting_payment':
        return row
    stripe.api_key = cfg('stripe_secret_key')
    checkout_session = stripe.checkout.Session.retrieve(checkout_session_id, expand=['payment_intent'])
    payment_intent = checkout_session.payment_intent
    if payment_intent and payment_intent.status == 'requires_capture':
        db.execute(
            "UPDATE paid_questions SET status = 'pending_review', stripe_payment_intent_id = ? WHERE id = ?",
            (payment_intent.id, row['id']),
        )
        db.commit()
    return db.execute('SELECT * FROM paid_questions WHERE id = ?', (row['id'],)).fetchone()


@app.route('/ask/success')
def ask_success():
    checkout_session_id = request.args.get('session_id', '')
    row = None
    if checkout_session_id:
        try:
            row = _confirm_paid_question_payment(checkout_session_id)
        except Exception:
            logger.exception('Could not confirm paid question payment')
    return render_template('ask_success.html', confirmed=bool(row and row['status'] == 'pending_review'))


@app.route('/ask/webhook', methods=['POST'])
def ask_webhook():
    webhook_secret = cfg('stripe_webhook_secret')
    if not webhook_secret:
        # No signing secret configured yet — the /ask/success redirect is the
        # primary confirmation path, so just no-op rather than trust an
        # unverified payload.
        return ('', 200)
    payload = request.get_data()
    sig_header = request.headers.get('Stripe-Signature', '')
    try:
        event = stripe.Webhook.construct_event(payload, sig_header, webhook_secret)
    except Exception:
        logger.exception('Stripe webhook signature verification failed')
        return ('', 400)

    if event['type'] == 'checkout.session.completed':
        checkout_session_id = event['data']['object']['id']
        try:
            _confirm_paid_question_payment(checkout_session_id)
        except Exception:
            logger.exception('Could not confirm paid question payment from webhook')
    return ('', 200)


@app.route('/paid-qa')
def paid_qa_page():
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can access Paid Q&A.', 'warning')
        return redirect(url_for('queue'))
    db = get_db()
    pending = db.execute(
        "SELECT * FROM paid_questions WHERE status = 'pending_review' ORDER BY created_at ASC"
    ).fetchall()
    history = db.execute(
        "SELECT * FROM paid_questions WHERE status IN ('answered', 'declined') "
        "ORDER BY decided_at DESC LIMIT 30"
    ).fetchall()
    return render_template('paid_qa.html', questions=pending, history=history, types=PAID_QA_TYPES)


@app.route('/paid-qa/<int:pq_id>/answer', methods=['GET', 'POST'])
def paid_qa_answer(pq_id):
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can answer Paid Q&A.', 'warning')
        return redirect(url_for('queue'))
    db = get_db()
    pq = db.execute('SELECT * FROM paid_questions WHERE id = ?', (pq_id,)).fetchone()
    if not pq or pq['status'] != 'pending_review':
        flash('That request is not awaiting an answer.', 'warning')
        return redirect(url_for('paid_qa_page'))

    if request.method == 'POST':
        answer_text = request.form.get('answer_text', '').strip()
        if not answer_text:
            flash('Write an answer before sending.', 'danger')
            return render_template('paid_qa_answer.html', pq=pq, types=PAID_QA_TYPES)

        stripe.api_key = cfg('stripe_secret_key')
        try:
            stripe.PaymentIntent.capture(pq['stripe_payment_intent_id'])
        except Exception as e:
            logger.exception('Stripe capture failed')
            flash(f'Could not charge the patient: {e}', 'danger')
            return render_template('paid_qa_answer.html', pq=pq, types=PAID_QA_TYPES)

        now = datetime.now(timezone.utc).isoformat()
        db.execute(
            "UPDATE paid_questions SET status = 'answered', answer_text = ?, decided_by_id = ?, "
            "decided_at = ? WHERE id = ?",
            (answer_text, session['user_id'], now, pq_id),
        )
        db.commit()

        email_error = _send_email(
            pq['patient_email'],
            'Your question to Shore Gastroenterology',
            f"Hi {pq['patient_name']},\n\nThanks for your question:\n\n\"{pq['question_text']}\"\n\n"
            f"Dr Tu's answer:\n\n{answer_text}\n\nThis was charged at "
            f"${pq['amount_cents'] / 100:.2f} as agreed when you submitted your request.",
        )
        if email_error:
            flash(f'Charged and saved, but the email to the patient failed: {email_error}', 'warning')
        else:
            flash('Answer sent and payment captured.', 'success')
        return redirect(url_for('paid_qa_page'))

    return render_template('paid_qa_answer.html', pq=pq, types=PAID_QA_TYPES)


@app.route('/paid-qa/<int:pq_id>/decline', methods=['POST'])
def paid_qa_decline(pq_id):
    if session.get('role') not in FULL_ACCESS_ROLES:
        flash('Only Dr Tu or Sally can decline Paid Q&A.', 'warning')
        return redirect(url_for('queue'))
    db = get_db()
    pq = db.execute('SELECT * FROM paid_questions WHERE id = ?', (pq_id,)).fetchone()
    if not pq or pq['status'] != 'pending_review':
        flash('That request is not awaiting a decision.', 'warning')
        return redirect(url_for('paid_qa_page'))

    reason = request.form.get('reason', '').strip()
    stripe.api_key = cfg('stripe_secret_key')
    try:
        stripe.PaymentIntent.cancel(pq['stripe_payment_intent_id'])
    except Exception as e:
        logger.exception('Stripe cancel failed')
        flash(f'Could not release the hold: {e}', 'danger')
        return redirect(url_for('paid_qa_page'))

    now = datetime.now(timezone.utc).isoformat()
    message = f"Paid Q&A referred to appointment (not charged). Original request: {pq['question_text']}"
    if reason:
        message += f'\n\nReason given: {reason}'
    cur = db.execute(
        'INSERT INTO tasks (created_at, patient_name, phone_number, message_text, source_label, status) '
        'VALUES (?, ?, ?, ?, ?, ?)',
        (now, pq['patient_name'], pq['patient_mobile'], message, 'Paid Q&A — needs appointment', 'open'),
    )
    linked_task_id = cur.lastrowid

    db.execute(
        "UPDATE paid_questions SET status = 'declined', decided_by_id = ?, decided_at = ?, "
        "linked_task_id = ? WHERE id = ?",
        (session['user_id'], now, linked_task_id, pq_id),
    )
    db.commit()

    email_error = _send_email(
        pq['patient_email'],
        'Your question to Shore Gastroenterology',
        f"Hi {pq['patient_name']},\n\nDr Tu has reviewed your question and believes it's best "
        "addressed with an appointment rather than by message. You have not been charged for "
        "this request. Our team will be in touch to help arrange a booking.",
    )
    if email_error:
        flash(f'Released the hold, but the email to the patient failed: {email_error}', 'warning')
    else:
        flash('Declined — not charged, patient notified, and a booking task was created.', 'success')
    return redirect(url_for('paid_qa_page'))


# ---------- Gmail polling ----------

def poll_gmail():
    """Fetch new Solium/Halaxy emails and insert them as tasks. Returns (count_imported, error_or_None)."""
    db = sqlite3.connect(str(DB_PATH))
    db.row_factory = sqlite3.Row
    try:
        gmail_address = db.execute(
            "SELECT value FROM config WHERE key = 'gmail_address'"
        ).fetchone()
        gmail_password = db.execute(
            "SELECT value FROM config WHERE key = 'gmail_app_password'"
        ).fetchone()
        gmail_folder = db.execute(
            "SELECT value FROM config WHERE key = 'gmail_folder'"
        ).fetchone()
        gmail_address = gmail_address['value'] if gmail_address else None
        gmail_password = gmail_password['value'] if gmail_password else None
        gmail_folder = gmail_folder['value'] if gmail_folder else 'INBOX'
        if not gmail_address or not gmail_password:
            return 0, 'Gmail is not set up yet — configure it under Settings first.'

        existing_ids = {
            row['gmail_message_id']
            for row in db.execute(
                'SELECT gmail_message_id FROM tasks WHERE gmail_message_id IS NOT NULL'
            ).fetchall()
        }
        try:
            new_emails = gmail_poller.fetch_new_patient_emails(
                gmail_address, gmail_password, existing_ids, folder=gmail_folder
            )
        except Exception as e:
            logger.exception('Gmail poll failed')
            return 0, str(e)

        count = 0
        for item in new_emails:
            try:
                db.execute(
                    'INSERT INTO tasks (created_at, patient_name, phone_number, message_text, '
                    'source_label, gmail_message_id, status, intake_source, intake_kind) '
                    'VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)',
                    (
                        datetime.now(timezone.utc).isoformat(),
                        item['patient_name'],
                        item['phone_number'],
                        item['message_text'],
                        item['source_label'],
                        item['message_id'],
                        'open',
                        item.get('intake_source'),
                        item.get('intake_kind'),
                    ),
                )
                count += 1
            except sqlite3.IntegrityError:
                continue
        db.commit()
        return count, None
    finally:
        db.close()


def poll_fax_inbox():
    """Fetch new VOIP.net fax notifications and save them as unfiled fax
    documents. Returns (count_imported, error_or_None)."""
    db = sqlite3.connect(str(DB_PATH))
    db.row_factory = sqlite3.Row
    try:
        fax_address = db.execute("SELECT value FROM config WHERE key = 'fax_gmail_address'").fetchone()
        fax_password = db.execute("SELECT value FROM config WHERE key = 'fax_gmail_app_password'").fetchone()
        fax_folder = db.execute("SELECT value FROM config WHERE key = 'fax_gmail_folder'").fetchone()
        fax_address = fax_address['value'] if fax_address else None
        fax_password = fax_password['value'] if fax_password else None
        fax_folder = fax_folder['value'] if fax_folder else 'INBOX'
        if not fax_address or not fax_password:
            return 0, 'Fax inbox is not set up yet — configure it under Settings first.'

        existing_ids = {
            row['gmail_message_id']
            for row in db.execute(
                'SELECT gmail_message_id FROM fax_documents WHERE gmail_message_id IS NOT NULL'
            ).fetchall()
        }
        try:
            new_faxes = fax_poller.fetch_new_faxes(fax_address, fax_password, existing_ids, folder=fax_folder)
        except Exception as e:
            logger.exception('Fax poll failed')
            return 0, str(e)

        count = 0
        for item in new_faxes:
            now = datetime.now(timezone.utc).isoformat()
            try:
                cur = db.execute(
                    'INSERT INTO fax_documents (received_at, from_number, pdf_filename, gmail_message_id) '
                    'VALUES (?, ?, ?, ?)',
                    (now, item['from_number'], '', item['message_id']),
                )
            except sqlite3.IntegrityError:
                continue
            fax_id = cur.lastrowid
            filename = f'{fax_id}.pdf'
            (FAX_DIR / filename).write_bytes(item['pdf_bytes'])
            db.execute('UPDATE fax_documents SET pdf_filename = ? WHERE id = ?', (filename, fax_id))
            count += 1
        db.commit()
        return count, None
    finally:
        db.close()


def poll_referral_emails():
    """Fetch referral letters arriving as a PDF attachment (not an actual fax)
    to the same fax mailbox, and save them as unfiled documents alongside
    faxes. Returns (count_imported, error_or_None). Reuses the fax mailbox's
    existing address/app-password - never writes to those config keys."""
    db = sqlite3.connect(str(DB_PATH))
    db.row_factory = sqlite3.Row
    try:
        fax_address = db.execute("SELECT value FROM config WHERE key = 'fax_gmail_address'").fetchone()
        fax_password = db.execute("SELECT value FROM config WHERE key = 'fax_gmail_app_password'").fetchone()
        fax_folder = db.execute("SELECT value FROM config WHERE key = 'fax_gmail_folder'").fetchone()
        fax_address = fax_address['value'] if fax_address else None
        fax_password = fax_password['value'] if fax_password else None
        fax_folder = fax_folder['value'] if fax_folder else 'INBOX'
        if not fax_address or not fax_password:
            return 0, 'Fax inbox is not set up yet — configure it under Settings first.'

        existing_ids = {
            row['gmail_message_id']
            for row in db.execute(
                'SELECT gmail_message_id FROM fax_documents WHERE gmail_message_id IS NOT NULL'
            ).fetchall()
        }
        try:
            new_emails = referral_email_poller.fetch_new_referral_emails(
                fax_address, fax_password, existing_ids, folder=fax_folder
            )
        except Exception as e:
            logger.exception('Referral email poll failed')
            return 0, str(e)

        count = 0
        for item in new_emails:
            now = datetime.now(timezone.utc).isoformat()
            try:
                cur = db.execute(
                    'INSERT INTO fax_documents (received_at, pdf_filename, gmail_message_id, source, '
                    'from_address, subject) VALUES (?, ?, ?, ?, ?, ?)',
                    (now, '', item['message_id'], 'email', item['from_address'], item['subject']),
                )
            except sqlite3.IntegrityError:
                continue
            fax_id = cur.lastrowid
            filename = f'{fax_id}.pdf'
            (FAX_DIR / filename).write_bytes(item['pdf_bytes'])
            db.execute('UPDATE fax_documents SET pdf_filename = ? WHERE id = ?', (filename, fax_id))
            count += 1
        db.commit()
        return count, None
    finally:
        db.close()


def start_scheduler():
    scheduler = BackgroundScheduler()
    db = sqlite3.connect(str(DB_PATH))
    row = db.execute("SELECT value FROM config WHERE key = 'poll_interval_seconds'").fetchone()
    db.close()
    interval = int(row[0]) if row and row[0] else 90
    scheduler.add_job(poll_gmail, 'interval', seconds=interval, id='gmail_poll', replace_existing=True)
    scheduler.add_job(poll_fax_inbox, 'interval', seconds=interval, id='fax_poll', replace_existing=True)
    scheduler.add_job(poll_referral_emails, 'interval', seconds=interval, id='referral_email_poll', replace_existing=True)
    scheduler.start()
    return scheduler


init_db()

if os.environ.get('WERKZEUG_RUN_MAIN') != 'true' or not app.debug:
    _scheduler = start_scheduler()


if __name__ == '__main__':
    app.run(debug=False, host='0.0.0.0', port=int(os.environ.get('PORT', 5010)))
