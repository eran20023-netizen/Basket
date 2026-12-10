import os
import shutil
import asyncio
import json
import base64
import math
import requests
from requests.adapters import HTTPAdapter
import time
import uuid
import random
import re
import threading
from datetime import datetime
from concurrent.futures import ThreadPoolExecutor, as_completed
from aiogram import Bot, Dispatcher, F, Router
from aiogram.types import (
    Message,
    CallbackQuery,
    FSInputFile,
    InlineKeyboardMarkup,
    InlineKeyboardButton,
)
from aiogram.filters import Command
from aiogram.exceptions import TelegramBadRequest

BOT_TOKEN = os.getenv("BOT_TOKEN")

router = Router()

SESSION_BASE_DIR = "basket_sessions"
if os.path.exists(SESSION_BASE_DIR):
    shutil.rmtree(SESSION_BASE_DIR, ignore_errors=True)
os.makedirs(SESSION_BASE_DIR, exist_ok=True)

# فایل ذخیره‌سازی دائمی پروکسی‌ها (بدون هیچ پروکسی هاردکد شده داخل کد)
PROXIES_FILE = "proxies.json"

# تنظیمات سرعت و همزمانی
MAX_WORKERS = 20                 # پردازش سریع و همزمان اکانت‌ها
PROXY_CHECK_WORKERS = 30         # تست سریع و همزمان پروکسی‌ها روی اکالا
CONNECT_TIMEOUT = 6              # تایم‌اوت اتصال (ثانیه) برای رد شدن سریع از پروکسی‌های خراب
READ_TIMEOUT = 15                # تایم‌اوت دریافت پاسخ از اکالا (ثانیه)
FETCH_TIMEOUT = (5, 12)          # تایم‌اوت دریافت فایل اکانت از لینک
PROXY_CHECK_TIMEOUT = (5, 8)     # تایم‌اوت چکر پروکسی روی اکالا
PROXY_COOLDOWN_SECONDS = 60      # قرنطینه موقت پروکسی خراب در حین اجرا

# آدرس تست چکر پروکسی روی سرور اکالا
OKALA_CHECK_URL = "https://apigateway.okala.com/api/opex/v4/stores/nearby"
OKALA_CHECK_PARAMS = {"latitude": 35.69975, "longitude": 51.33551}

# شعاع جابجایی مجاز روی نقشه بر حسب متر (بین ۸ تا ۴۵ متر؛ در همان کوچه/خیابان تا فروشگاه خارج نشود)
MIN_OFFSET_METERS = 8.0
MAX_OFFSET_METERS = 45.0

# بافر جمع‌آوری لینک‌ها برای مواقعی که تلگرام ۱۵۰ لینک را به چند پیام تقسیم می‌کند
USER_BATCH_BUFFERS = {}

# وضعیت ورودی کاربران در پنل مدیریت (برای دریافت متن یا فایل پروکسی)
USER_INPUT_STATE = {}

# قفل جلوگیری از اجرای همزمان چند چکر پروکسی
PROXY_CHECK_RUNNING = False
LAST_CHECK_REPORT_LINES = []

# سشن HTTP اختصاصی هر ترد (Connection Pooling برای افزایش شدید سرعت)
_THREAD_LOCAL = threading.local()


def get_thread_session() -> requests.Session:
    session = getattr(_THREAD_LOCAL, "session", None)
    if session is None:
        session = requests.Session()
        adapter = HTTPAdapter(pool_connections=32, pool_maxsize=32, max_retries=0)
        session.mount("http://", adapter)
        session.mount("https://", adapter)
        _THREAD_LOCAL.session = session
    return session


# ==============================================================================
# مدیریت پویا و هوشمند پروکسی‌ها (ذخیره‌سازی در فایل + چرخش هوشمند + قرنطینه خراب‌ها)
# ==============================================================================
def normalize_proxy(raw_line: str):
    """
    پشتیبانی از فرمت‌های رایج پروکسی:
    - http://user:pass@ip:port
    - https://user:pass@ip:port
    - socks5://user:pass@ip:port
    - user:pass@ip:port
    - ip:port:user:pass
    - ip:port
    """
    line = raw_line.strip()
    if not line or line.startswith("#"):
        return None

    # اگر خط شامل فاصله بود فقط بخش اول را بررسی می‌کنیم
    line = line.split()[0].strip()

    if re.match(r"^(https?|socks5h?|socks4)://", line, re.IGNORECASE):
        return line

    if "@" in line:
        return f"http://{line}"

    parts = line.split(":")
    if len(parts) == 2:
        host, port = parts[0].strip(), parts[1].strip()
        if host and port.isdigit():
            return f"http://{host}:{port}"
    elif len(parts) == 4:
        host, port, user, pwd = (p.strip() for p in parts)
        if host and port.isdigit() and user:
            return f"http://{user}:{pwd}@{host}:{port}"

    return None


def parse_proxies_text(text: str) -> list[str]:
    proxies = []
    seen = set()
    for raw_line in text.splitlines():
        normalized = normalize_proxy(raw_line)
        if normalized and normalized not in seen:
            seen.add(normalized)
            proxies.append(normalized)
    return proxies


class ProxyManager:
    def __init__(self, filepath: str = PROXIES_FILE):
        self.filepath = filepath
        self._lock = threading.RLock()
        self.proxies: list[str] = []
        self.healthy: list[str] = []
        self.dead: list[str] = []
        self.last_check: str | None = None
        self._fail_counts: dict[str, int] = {}
        self._cooldown_until: dict[str, float] = {}
        self._rr_index = 0
        self.load()

    def load(self):
        with self._lock:
            if not os.path.exists(self.filepath):
                self.proxies = []
                self.healthy = []
                self.dead = []
                self.last_check = None
                return
            try:
                with open(self.filepath, "r", encoding="utf-8") as f:
                    data = json.load(f)
                self.proxies = list(dict.fromkeys(data.get("proxies", [])))
                proxy_set = set(self.proxies)
                self.healthy = [p for p in data.get("healthy", []) if p in proxy_set]
                self.dead = [p for p in data.get("dead", []) if p in proxy_set]
                self.last_check = data.get("last_check")
            except Exception:
                self.proxies = []
                self.healthy = []
                self.dead = []
                self.last_check = None

    def save(self):
        with self._lock:
            payload = {
                "proxies": self.proxies,
                "healthy": self.healthy,
                "dead": self.dead,
                "last_check": self.last_check,
            }
            tmp_path = f"{self.filepath}.tmp"
            with open(tmp_path, "w", encoding="utf-8") as f:
                json.dump(payload, f, ensure_ascii=False, indent=2)
            os.replace(tmp_path, self.filepath)

    def add_proxies(self, new_proxies: list[str]) -> tuple[int, int]:
        with self._lock:
            existing = set(self.proxies)
            added = 0
            for p in new_proxies:
                if p not in existing:
                    self.proxies.append(p)
                    existing.add(p)
                    added += 1
            self.save()
            return added, len(self.proxies)

    def replace_proxies(self, new_proxies: list[str]) -> int:
        with self._lock:
            self.proxies = list(dict.fromkeys(new_proxies))
            self.healthy = []
            self.dead = []
            self.last_check = None
            self._fail_counts.clear()
            self._cooldown_until.clear()
            self._rr_index = 0
            self.save()
            return len(self.proxies)

    def clear_proxies(self):
        with self._lock:
            self.proxies = []
            self.healthy = []
            self.dead = []
            self.last_check = None
            self._fail_counts.clear()
            self._cooldown_until.clear()
            self._rr_index = 0
            self.save()

    def update_check_results(self, healthy_sorted: list[str], dead_list: list[str]):
        with self._lock:
            proxy_set = set(self.proxies)
            self.healthy = [p for p in healthy_sorted if p in proxy_set]
            self.dead = [p for p in dead_list if p in proxy_set]
            self.last_check = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            self._fail_counts.clear()
            self._cooldown_until.clear()
            self.save()

    def remove_dead_proxies(self) -> tuple[int, int]:
        with self._lock:
            if not self.dead:
                return 0, len(self.proxies)
            dead_set = set(self.dead)
            before = len(self.proxies)
            self.proxies = [p for p in self.proxies if p not in dead_set]
            self.healthy = [p for p in self.healthy if p not in dead_set]
            self.dead = []
            for p in dead_set:
                self._fail_counts.pop(p, None)
                self._cooldown_until.pop(p, None)
            self.save()
            return before - len(self.proxies), len(self.proxies)

    def get_all(self) -> list[str]:
        with self._lock:
            return list(self.proxies)

    def get_stats(self) -> dict:
        with self._lock:
            total = len(self.proxies)
            healthy = len(self.healthy)
            dead = len(self.dead)
            untested = max(0, total - healthy - dead)
            return {
                "total": total,
                "healthy": healthy,
                "dead": dead,
                "untested": untested,
                "last_check": self.last_check,
            }

    def pick_proxy(self, exclude: set[str] | None = None) -> tuple[str | None, dict | None]:
        """
        انتخاب هوشمند پروکسی:
        1. اولویت با پروکسی‌های سالمِ تست‌شده (بدون قرنطینه)
        2. در نبود لیست سالم، انتخاب از کل پروکسی‌های غیرقرنطینه
        3. چرخش منظم (Round-Robin) برای توزیع یکنواخت فشار
        """
        with self._lock:
            if not self.proxies:
                return None, None

            now = time.time()
            exclude = exclude or set()

            primary_pool = self.healthy if self.healthy else self.proxies
            candidates = [
                p for p in primary_pool
                if p not in exclude and self._cooldown_until.get(p, 0) <= now
            ]

            if not candidates and self.healthy:
                candidates = [
                    p for p in self.proxies
                    if p not in exclude and self._cooldown_until.get(p, 0) <= now
                ]

            if not candidates:
                candidates = [p for p in self.proxies if p not in exclude]

            if not candidates:
                candidates = self.proxies

            selected = candidates[self._rr_index % len(candidates)]
            self._rr_index = (self._rr_index + 1) % max(len(candidates), 1)
            return selected, {"http": selected, "https": selected}

    def report_success(self, proxy_url: str | None):
        if not proxy_url:
            return
        with self._lock:
            self._fail_counts.pop(proxy_url, None)
            self._cooldown_until.pop(proxy_url, None)

    def report_failure(self, proxy_url: str | None):
        if not proxy_url:
            return
        with self._lock:
            count = self._fail_counts.get(proxy_url, 0) + 1
            self._fail_counts[proxy_url] = count
            if count >= 2:
                self._cooldown_until[proxy_url] = time.time() + PROXY_COOLDOWN_SECONDS
                self._fail_counts[proxy_url] = 0


proxy_manager = ProxyManager()


# ==============================================================================
# توابع پایه دریافت اکانت، توکن و تولید آدرس‌های یکتا (حفظ کامل عملکرد اصلی)
# ==============================================================================
def fetch_data(url: str):
    session = get_thread_session()
    tried_proxies = set()

    for attempt in range(3):
        # تلاش مستقیم در دور اول برای سرعت بالاتر
        if attempt == 0:
            try:
                res = session.get(url, timeout=FETCH_TIMEOUT)
                if res.status_code == 200:
                    return res.json()
            except Exception:
                pass

        proxy_url, proxy_dict = proxy_manager.pick_proxy(exclude=tried_proxies)
        if proxy_url:
            tried_proxies.add(proxy_url)
            try:
                res = session.get(url, proxies=proxy_dict, timeout=FETCH_TIMEOUT)
                if res.status_code == 200:
                    proxy_manager.report_success(proxy_url)
                    return res.json()
                elif res.status_code in (403, 407, 429, 502, 503, 504):
                    proxy_manager.report_failure(proxy_url)
            except Exception:
                proxy_manager.report_failure(proxy_url)
        else:
            # اگر پروکسی تنظیم نشده باشد، تلاش مستقیم
            try:
                res = session.get(url, timeout=FETCH_TIMEOUT)
                if res.status_code == 200:
                    return res.json()
            except Exception:
                pass

        time.sleep(0.35 + attempt * 0.35)
    return None


def get_tokens_from_data(data):
    access_token, refresh_token = None, None
    try:
        for cookie in data.get('cookies', []):
            if cookie.get('name') == 'tokenMS':
                access_token = cookie.get('value')
            elif cookie.get('name') == 'refresh_token':
                refresh_token = cookie.get('value')
        if not access_token or not refresh_token:
            for origin in data.get('origins', []):
                for item in origin.get('localStorage', []):
                    if item.get('name') == 'tokenMS':
                        access_token = item.get('value')
                    elif item.get('name') == 'refresh_token':
                        refresh_token = item.get('value')
    except Exception:
        pass
    return access_token, refresh_token


def update_tokens_in_data(data, old_acc, new_acc, old_ref, new_ref):
    try:
        content = json.dumps(data, ensure_ascii=False)
        if old_acc and new_acc:
            content = content.replace(old_acc, new_acc)
        if old_ref and new_ref:
            content = content.replace(old_ref, new_ref)
        return json.loads(content)
    except Exception:
        return data


def update_map_info_in_data(data, new_lat, new_lng, new_address_text):
    """همگام‌سازی مختصات جدید در localStorage اکانت هدف (در صورت وجود)"""
    try:
        for origin in data.get('origins', []):
            for item in origin.get('localStorage', []):
                if item.get('name') == 'mapInfo' and item.get('value'):
                    map_info = json.loads(item['value'])
                    if isinstance(map_info, dict):
                        if 'selectedCity' in map_info and isinstance(map_info['selectedCity'], dict):
                            map_info['selectedCity']['lat'] = new_lat
                            map_info['selectedCity']['lng'] = new_lng
                        if 'lat' in map_info:
                            map_info['lat'] = new_lat
                        if 'lng' in map_info:
                            map_info['lng'] = new_lng
                        if 'address' in map_info and new_address_text:
                            map_info['address'] = new_address_text
                        item['value'] = json.dumps(map_info, ensure_ascii=False)
    except Exception:
        pass
    return data


def get_user_id_from_token(token):
    try:
        payload = token.split('.')[1]
        payload += '=' * (-len(payload) % 4)
        decoded_bytes = base64.urlsafe_b64decode(payload)
        data = json.loads(decoded_bytes)

        uid = data.get('userId') or data.get('alternativeCustomerId')
        if uid:
            return int(uid)
        return 0
    except Exception:
        return 0


def generate_unique_addresses(base_addr, count, min_meters=MIN_OFFSET_METERS, max_meters=MAX_OFFSET_METERS):
    """
    تولید مختصات، پلاک و واحد کاملاً غیرتکراری برای تمام اکانت‌ها (مثلاً ۱۵۰ اکانت)
    با حرکت چرخشی (بالا، پایین، راست، چپ و قطرها) در شعاع بسیار نزدیک (۸ تا ۴۵ متر)
    تا فروشگاه به هیچ عنوان از محدوده خارج نشود.
    """
    base_lat = float(base_addr['lat'])
    base_lng = float(base_addr['lng'])
    base_text = base_addr.get('address', 'آدرس ثبت شده از نقشه')
    base_plaque = str(base_addr.get('plaque', '0'))
    base_unit = str(base_addr.get('unit', '1'))

    meters_to_lat = 1.0 / 111111.0
    cos_lat = math.cos(math.radians(base_lat))
    meters_to_lng = 1.0 / (111111.0 * max(cos_lat, 0.2))

    directions = [
        (1.0, 0.0, "بالا (شمال)"),
        (-1.0, 0.0, "پایین (جنوب)"),
        (0.0, 1.0, "راست (شرق)"),
        (0.0, -1.0, "چپ (غرب)"),
        (0.7071, 0.7071, "بالا-راست"),
        (-0.7071, -0.7071, "پایین-چپ"),
        (0.7071, -0.7071, "بالا-چپ"),
        (-0.7071, 0.7071, "پایین-راست"),
    ]

    plaque_unit_pool = [
        (str(p), str(u))
        for p in range(1, 160)
        for u in range(1, 11)
        if not (str(p) == base_plaque and str(u) == base_unit)
    ]
    random.shuffle(plaque_unit_pool)

    total_rings = max(1, math.ceil(count / len(directions)))
    used_coords = {(round(base_lat, 6), round(base_lng, 6))}
    address_list = []

    for idx in range(count):
        dir_idx = idx % len(directions)
        ring_idx = idx // len(directions)
        d_lat_sign, d_lng_sign, dir_label = directions[dir_idx]

        if total_rings <= 1:
            base_dist = (min_meters + max_meters) / 2.0
        else:
            base_dist = min_meters + (max_meters - min_meters) * (ring_idx / (total_rings - 1))

        new_lat, new_lng = base_lat, base_lng
        for _ in range(20):
            jitter_dist = base_dist + random.uniform(-1.5, 1.5)
            jitter_dist = max(min_meters * 0.8, min(max_meters, jitter_dist))

            perp_lat = -d_lng_sign * random.uniform(-2.0, 2.0)
            perp_lng = d_lat_sign * random.uniform(-2.0, 2.0)

            offset_north_m = d_lat_sign * jitter_dist + perp_lat
            offset_east_m = d_lng_sign * jitter_dist + perp_lng

            new_lat = round(base_lat + offset_north_m * meters_to_lat, 6)
            new_lng = round(base_lng + offset_east_m * meters_to_lng, 6)

            if (new_lat, new_lng) not in used_coords:
                used_coords.add((new_lat, new_lng))
                break

        plaque_val, unit_val = plaque_unit_pool[idx % len(plaque_unit_pool)]

        address_list.append({
            'lat': new_lat,
            'lng': new_lng,
            'address': base_text,
            'plaque': plaque_val,
            'unit': unit_val,
            'direction': dir_label,
            'distance_m': round(math.hypot(
                (new_lat - base_lat) / meters_to_lat,
                (new_lng - base_lng) / meters_to_lng
            ), 1)
        })

    return address_list


# ==============================================================================
# ارتباط بهینه‌شده با API اکالا
# ==============================================================================
class OkalaAPI:
    BASE_HEADERS = {
        'accept': 'application/json, text/plain, */*',
        'source': 'okala',
        'ui-version': '2.0',
        'origin': 'https://www.okala.com',
        'sec-ch-ua': '"Chromium";v="137", "Not/A)Brand";v="24"',
        'sec-ch-ua-mobile': '?1',
        'sec-ch-ua-platform': '"Android"',
        'User-Agent': 'Mozilla/5.0 (Linux; Android 10; K) AppleWebKit/537.36 Chrome/137.0.0.0 Mobile'
    }

    def __init__(self):
        self.request_logs = []
        self.log_lock = threading.Lock()
        self.base_headers = self.BASE_HEADERS.copy()

    def log_request(self, method, url, status_code, response_text):
        timestamp = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        short_resp = str(response_text)
        if len(short_resp) > 600:
            short_resp = short_resp[:600] + "... [TRUNCATED]"
        log_entry = f"[{timestamp}] {method} {url}\nStatus: {status_code}\nResponse: {short_resp}\n{'-'*50}\n"
        with self.log_lock:
            self.request_logs.append(log_entry)

    def make_request(self, method, url, access_token=None, **kwargs):
        headers = self.base_headers.copy()
        headers['X-Correlation-Id'] = str(uuid.uuid4())
        headers['X-User-Unique-Id'] = str(uuid.uuid4())
        headers['session-id'] = str(uuid.uuid4())

        if access_token:
            headers['Authorization'] = f'Bearer {access_token}'

        if 'headers' in kwargs:
            headers.update(kwargs.pop('headers'))

        session = get_thread_session()
        tried_proxies = set()
        last_status, last_resp = 0, "Network Error"

        for attempt in range(3):
            proxy_url, current_proxy = proxy_manager.pick_proxy(exclude=tried_proxies)
            if proxy_url:
                tried_proxies.add(proxy_url)

            try:
                res = session.request(
                    method,
                    url,
                    headers=headers,
                    proxies=current_proxy,
                    timeout=(CONNECT_TIMEOUT, READ_TIMEOUT),
                    **kwargs
                )
                self.log_request(method, url, res.status_code, res.text)

                if res.status_code == 200:
                    proxy_manager.report_success(proxy_url)
                    try:
                        return 200, res.json()
                    except Exception:
                        return 200, {}
                elif res.status_code == 401:
                    proxy_manager.report_success(proxy_url)
                    return 401, {}
                elif res.status_code in (403, 407, 429, 500, 502, 503, 504):
                    proxy_manager.report_failure(proxy_url)
                    last_status, last_resp = res.status_code, res.text
                    time.sleep(0.4 + attempt * 0.4)
                    continue
                else:
                    proxy_manager.report_success(proxy_url)
                    return res.status_code, res.text
            except Exception as e:
                proxy_manager.report_failure(proxy_url)
                self.log_request(method, url, "EXCEPTION", str(e))
                time.sleep(0.35 + attempt * 0.35)
                continue

        return last_status, last_resp

    def refresh_token(self, refresh_token):
        url = "https://apigateway.okala.com/api/v1/accounts/tokens"
        data = {
            "grant_type": "refresh_token",
            "client_id": "customer_client_id",
            "client_secret": "u_M{'57j!%LI21#",
            "scope": "offline_access",
            "refresh_token": refresh_token
        }
        headers = {"content-type": "application/x-www-form-urlencoded"}
        status, response_data = self.make_request('POST', url, headers=headers, data=data)
        if status == 200 and isinstance(response_data, dict):
            return response_data.get('access_token'), response_data.get('refresh_token')
        return None, None

    def get_address(self, token, uid):
        url = 'https://apigateway.okala.com/api/voyager/CustomerAddress/CustomerAddressForReact'
        return self.make_request('GET', url, token, params={'customerId': uid})

    def add_address(self, token, uid, addr_data):
        url = 'https://apigateway.okala.com/api/voyager/C/CustomerAccount/AddAddress/'

        plaque_val = addr_data.get('plaque', '1')
        unit_val = addr_data.get('unit', '1')
        address_text = addr_data.get('address', 'آدرس ثبت شده از نقشه')

        payload = {
            'id': 0,
            'customerId': uid,
            'mobilePhone': '',
            'ShoppingSectorPartId': '0',
            'shoppingSectorId': '0',
            'plaque': str(plaque_val),
            'unit': str(unit_val),
            'lat': float(addr_data['lat']),
            'lng': float(addr_data['lng']),
            'title': None,
            'addressTypeId': 3,
            'oprationDuration': random.randint(10000, 20000),
            'address': address_text,
            'mapPlatform': 'ParsiMap'
        }
        return self.make_request('POST', url, token, json=payload)

    def get_stores(self, token, lat, lng, uid):
        url = 'https://apigateway.okala.com/api/opex/v4/stores/nearby'
        params = {'latitude': lat, 'longitude': lng}
        return self.make_request('GET', url, token, params=params)

    def get_cart(self, token, uid, store_ids):
        url = 'https://apigateway.okala.com/api/Basket/v4/ShoppingCart/GetCustomerShoppingCartItems'
        params = {'CustomerId': uid, 'StoreIds': store_ids, 'isFromCartPage': 'false'}
        return self.make_request('GET', url, token, params=params)

    def add_to_cart(self, token, uid, store_id, product_id):
        url = 'https://apigateway.okala.com/api/Basket/v2/ShoppingCart/AddToShoppingCart'
        payload = {
            'storeId': store_id, 'customerId': uid, 'productId': product_id, 'quantity': 1,
            'isSupplier': False, 'replaceItemMethodCode': -1, 'sectorId': '0', 'sectorPartId': '0',
            'productStoreId': '0', 'queryId': None
        }
        return self.make_request('POST', url, token, json=payload)


# ==============================================================================
# چکر پروکسی اختصاصی روی سرور اکالا
# ==============================================================================
def check_single_proxy_okala(proxy_url: str) -> dict:
    """
    تست واقعی پروکسی روی API اکالا (apigateway.okala.com).
    پروکسی زمانی سالم است که اکالا بدون بلاک/WAF پاسخ معتبر JSON (200 یا 401 API) برگرداند.
    """
    headers = OkalaAPI.BASE_HEADERS.copy()
    headers['X-Correlation-Id'] = str(uuid.uuid4())
    headers['X-User-Unique-Id'] = str(uuid.uuid4())
    headers['session-id'] = str(uuid.uuid4())

    proxies = {"http": proxy_url, "https": proxy_url}
    start = time.perf_counter()

    try:
        session = get_thread_session()
        res = session.get(
            OKALA_CHECK_URL,
            headers=headers,
            params=OKALA_CHECK_PARAMS,
            proxies=proxies,
            timeout=PROXY_CHECK_TIMEOUT,
        )
        latency_ms = int((time.perf_counter() - start) * 1000)
        body_lower = (res.text or "")[:400].lower()
        is_html_block = any(
            marker in body_lower
            for marker in ("<html", "<!doctype", "cloudflare", "access denied", "arvancloud")
        )

        if res.status_code == 200 and not is_html_block:
            try:
                res.json()
                return {"proxy": proxy_url, "ok": True, "latency_ms": latency_ms, "reason": "200 OK"}
            except Exception:
                return {"proxy": proxy_url, "ok": False, "latency_ms": latency_ms, "reason": "پاسخ غیر JSON"}
        elif res.status_code == 401 and not is_html_block:
            return {"proxy": proxy_url, "ok": True, "latency_ms": latency_ms, "reason": "401 (اکالا در دسترس)"}
        elif res.status_code == 403:
            return {"proxy": proxy_url, "ok": False, "latency_ms": latency_ms, "reason": "403 بلاک روی اکالا"}
        elif res.status_code == 407:
            return {"proxy": proxy_url, "ok": False, "latency_ms": latency_ms, "reason": "407 خطای احراز هویت پروکسی"}
        elif res.status_code == 429:
            return {"proxy": proxy_url, "ok": False, "latency_ms": latency_ms, "reason": "429 محدودیت نرخ"}
        else:
            return {"proxy": proxy_url, "ok": False, "latency_ms": latency_ms, "reason": f"HTTP {res.status_code}"}
    except requests.exceptions.ConnectTimeout:
        return {"proxy": proxy_url, "ok": False, "latency_ms": 99999, "reason": "تایم‌اوت اتصال"}
    except requests.exceptions.ReadTimeout:
        return {"proxy": proxy_url, "ok": False, "latency_ms": 99999, "reason": "تایم‌اوت پاسخ اکالا"}
    except requests.exceptions.ProxyError:
        return {"proxy": proxy_url, "ok": False, "latency_ms": 99999, "reason": "خطای پروکسی / خاموش"}
    except requests.exceptions.SSLError:
        return {"proxy": proxy_url, "ok": False, "latency_ms": 99999, "reason": "خطای SSL"}
    except Exception as e:
        err_name = type(e).__name__
        return {"proxy": proxy_url, "ok": False, "latency_ms": 99999, "reason": err_name}


def check_all_proxies_okala(proxies: list[str], progress_state: dict) -> tuple[list[dict], list[dict]]:
    healthy_results = []
    dead_results = []
    workers = min(PROXY_CHECK_WORKERS, max(1, len(proxies)))

    with ThreadPoolExecutor(max_workers=workers) as executor:
        futures = [executor.submit(check_single_proxy_okala, p) for p in proxies]
        for future in as_completed(futures):
            try:
                res = future.result()
            except Exception as e:
                res = {"proxy": "unknown", "ok": False, "latency_ms": 99999, "reason": str(e)}

            if res["ok"]:
                healthy_results.append(res)
                progress_state["healthy"] += 1
            else:
                dead_results.append(res)
                progress_state["dead"] += 1
            progress_state["checked"] += 1

    # مرتب‌سازی پروکسی‌های سالم بر اساس کمترین پینگ (سریع‌ترین‌ها اول)
    healthy_results.sort(key=lambda x: x["latency_ms"])
    proxy_manager.update_check_results(
        [r["proxy"] for r in healthy_results],
        [r["proxy"] for r in dead_results],
    )
    return healthy_results, dead_results


# ==============================================================================
# کالیبراسیون موازی شعاع و پردازش سریع سبدها
# ==============================================================================
def verify_and_calibrate_radius(api, token, uid, base_addr, target_store_id):
    """
    بررسی همزمان هر ۴ جهت اصلی برای اطمینان از حضور فروشگاه هدف در محدوده.
    در صورت نزدیک بودن به مرز فروشگاه، شعاع را خودکار کوچک‌تر می‌کند تا فروشگاه خارج نشود.
    """
    base_lat = float(base_addr['lat'])
    base_lng = float(base_addr['lng'])
    meters_to_lat = 1.0 / 111111.0
    cos_lat = math.cos(math.radians(base_lat))
    meters_to_lng = 1.0 / (111111.0 * max(cos_lat, 0.2))

    def _check_direction(d_lat, d_lng, radius):
        t_lat = round(base_lat + d_lat * radius * meters_to_lat, 6)
        t_lng = round(base_lng + d_lng * radius * meters_to_lng, 6)
        st_code, stores_res = api.get_stores(token, t_lat, t_lng, uid)
        if st_code == 200 and isinstance(stores_res, dict):
            stores = stores_res.get('data', {}).get('stores', [])
            store_ids = [s.get('storeId') for s in stores]
            return target_store_id in store_ids
        return True

    safe_max_radius = MAX_OFFSET_METERS
    directions = [(1, 0), (-1, 0), (0, 1), (0, -1)]

    with ThreadPoolExecutor(max_workers=4) as executor:
        for test_radius in (MAX_OFFSET_METERS, 25.0, 12.0):
            futures = [
                executor.submit(_check_direction, d_lat, d_lng, test_radius)
                for d_lat, d_lng in directions
            ]
            all_ok = all(f.result() for f in futures)
            if all_ok:
                safe_max_radius = test_radius
                break

    return min(MIN_OFFSET_METERS, safe_max_radius * 0.4), safe_max_radius


def worker_copy_basket(index, target_url, api, template_data, assigned_addr):
    time.sleep(random.uniform(0.02, 0.12))

    data = fetch_data(target_url)
    if not data:
        return index, target_url, "error_fetch", None, assigned_addr

    acc_token, ref_token = get_tokens_from_data(data)
    if not acc_token:
        return index, target_url, "error_token", data, assigned_addr

    uid = get_user_id_from_token(acc_token)
    if not uid or uid == 0:
        return index, target_url, "error_uuid", data, assigned_addr

    status, _ = api.add_address(acc_token, uid, assigned_addr)

    if status == 401 and ref_token:
        new_acc, new_ref = api.refresh_token(ref_token)
        if new_acc:
            data = update_tokens_in_data(data, acc_token, new_acc, ref_token, new_ref)
            acc_token = new_acc
            ref_token = new_ref or ref_token
            status, _ = api.add_address(acc_token, uid, assigned_addr)

    if status != 200:
        return index, target_url, "error_address", data, assigned_addr

    # به‌روزرسانی مختصات در localStorage فایل خروجی
    data = update_map_info_in_data(
        data,
        assigned_addr['lat'],
        assigned_addr['lng'],
        assigned_addr['address']
    )

    added_count = 0
    for item in template_data['items']:
        for _ in range(item['quantity']):
            c_status, _ = api.add_to_cart(acc_token, uid, template_data['store_id'], item['productId'])
            if c_status == 401 and ref_token:
                new_acc, new_ref = api.refresh_token(ref_token)
                if new_acc:
                    data = update_tokens_in_data(data, acc_token, new_acc, ref_token, new_ref)
                    acc_token = new_acc
                    ref_token = new_ref or ref_token
                    c_status, _ = api.add_to_cart(acc_token, uid, template_data['store_id'], item['productId'])
            if c_status == 200:
                added_count += 1
            time.sleep(random.uniform(0.05, 0.15))

    if added_count == 0 and len(template_data['items']) > 0:
        return index, target_url, "error_cart", data, assigned_addr

    return index, target_url, "success", data, assigned_addr


def process_all_links(session_dir, template_url, target_urls, progress_state=None):
    api = OkalaAPI()

    if progress_state is not None:
        progress_state["stage"] = "در حال دریافت اطلاعات اکانت مرجع..."

    template_data_json = fetch_data(template_url)
    if not template_data_json:
        return None, None, "خطا: امکان دریافت اطلاعات اکانت مرجع (اولین لینک) وجود ندارد."

    t_acc, t_ref = get_tokens_from_data(template_data_json)
    t_uid = get_user_id_from_token(t_acc)

    if not t_uid or t_uid == 0:
        return None, None, "خطا: ساختار توکن اکانت مرجع معتبر نمی‌باشد."

    if progress_state is not None:
        progress_state["stage"] = "در حال دریافت آدرس و سبد خرید مرجع..."

    status, addr_res = api.get_address(t_acc, t_uid)
    if status == 401 and t_ref:
        new_t_acc, new_t_ref = api.refresh_token(t_ref)
        if new_t_acc:
            template_data_json = update_tokens_in_data(template_data_json, t_acc, new_t_acc, t_ref, new_t_ref)
            t_acc = new_t_acc
            t_ref = new_t_ref or t_ref
            status, addr_res = api.get_address(t_acc, t_uid)

    template_addr = None
    if status == 200 and isinstance(addr_res, dict) and addr_res.get('data'):
        template_addr = addr_res['data'][0]
    else:
        api.log_request("INFO", "TemplateAddressFallback", 200, "No saved address found for template account. Using mapInfo as fallback.")
        lat, lng = 35.69975, 51.33551
        addr_text = "آدرس استخراج شده از نقشه"
        try:
            for origin in template_data_json.get('origins', []):
                for item in origin.get('localStorage', []):
                    if item.get('name') == 'mapInfo':
                        map_info = json.loads(item.get('value'))
                        if 'selectedCity' in map_info:
                            lat = map_info['selectedCity']['lat']
                            lng = map_info['selectedCity']['lng']
                            addr_text = map_info['selectedCity'].get('name', addr_text)
        except Exception as e:
            api.log_request("ERROR", "ParseMapInfo", 0, str(e))

        template_addr = {
            'lat': lat,
            'lng': lng,
            'address': addr_text,
            'plaque': '1',
            'unit': '1'
        }

    status, stores_res = api.get_stores(t_acc, template_addr['lat'], template_addr['lng'], t_uid)
    if status != 200 or not isinstance(stores_res, dict) or not stores_res.get('data', {}).get('stores'):
        return None, api.request_logs, "خطا: هیچ فروشگاهی برای مختصات اکانت مرجع یافت نشد."

    store_ids = [s['storeId'] for s in stores_res['data']['stores']]

    status, cart_res = api.get_cart(t_acc, t_uid, store_ids)
    if status != 200 or not isinstance(cart_res, dict) or not cart_res.get('data', {}).get('result'):
        return None, api.request_logs, "خطا: امکان بازیابی سبد خرید اکانت مرجع وجود ندارد."

    cart_data = cart_res['data']['result'][0]
    cart_items = cart_data.get('items', [])
    cart_store_id = cart_data.get('storeId')
    cart_store_name = cart_data.get('storeName', str(cart_store_id))

    if not cart_items:
        return None, api.request_logs, "خطا: سبد خرید اکانت مرجع خالی است."

    base_addr_info = {
        'lat': template_addr['lat'],
        'lng': template_addr['lng'],
        'address': template_addr.get('address', 'آدرس ثبت شده'),
        'plaque': template_addr.get('plaque', '1'),
        'unit': template_addr.get('unit', '1')
    }

    if progress_state is not None:
        progress_state["store_name"] = cart_store_name
        progress_state["stage"] = "در حال کالیبره کردن شعاع ایمن فروشگاه..."

    safe_min_m, safe_max_m = verify_and_calibrate_radius(
        api, t_acc, t_uid, base_addr_info, cart_store_id
    )

    unique_addresses = generate_unique_addresses(
        base_addr_info,
        len(target_urls),
        min_meters=safe_min_m,
        max_meters=safe_max_m
    )

    template_data = {
        'address': base_addr_info,
        'store_id': cart_store_id,
        'store_name': cart_store_name,
        'safe_max_m': safe_max_m,
        'items': cart_items
    }

    stats = {
        "total_targets": len(target_urls),
        "completed": 0,
        "success": 0,
        "error_fetch": 0,
        "error_address": 0,
        "error_cart": 0,
        "error_token": 0
    }
    if progress_state is not None:
        progress_state.update(stats)
        progress_state["store_name"] = cart_store_name
        progress_state["stage"] = "در حال ثبت آدرس و ساخت سبد خرید اکانت‌ها..."

    updated_dir = os.path.join(session_dir, "Updated_Accounts")
    os.makedirs(updated_dir, exist_ok=True)

    with open(os.path.join(updated_dir, "000_template_account.json"), "w", encoding="utf-8") as f:
        json.dump(template_data_json, f, ensure_ascii=False, indent=2)

    address_report_lines = [
        f"فروشگاه مرجع: {cart_store_name} (ID: {cart_store_id})",
        f"مختصات پایه: {base_addr_info['lat']}, {base_addr_info['lng']}",
        f"شعاع ایمن جابجایی: {safe_min_m:.1f} تا {safe_max_m:.1f} متر",
        "=" * 70
    ]

    used_filenames = set()
    results_by_index = {}

    workers = min(MAX_WORKERS, max(1, len(target_urls)))
    with ThreadPoolExecutor(max_workers=workers) as executor:
        futures = {
            executor.submit(
                worker_copy_basket,
                idx,
                url,
                api,
                template_data,
                unique_addresses[idx]
            ): (idx, url)
            for idx, url in enumerate(target_urls)
        }

        for future in as_completed(futures):
            idx, url = futures[future]
            try:
                _, _, result, updated_json, addr_used = future.result()
                if result == "success":
                    stats["success"] += 1
                elif result == "error_fetch":
                    stats["error_fetch"] += 1
                elif result in ["error_token", "error_uuid"]:
                    stats["error_token"] += 1
                elif result == "error_address":
                    stats["error_address"] += 1
                elif result == "error_cart":
                    stats["error_cart"] += 1

                if updated_json:
                    raw_name = url.strip('/').split('/')[-1]
                    raw_name = re.sub(r'[^a-zA-Z0-9_\-]', '_', raw_name)
                    if not raw_name or len(raw_name) < 3:
                        raw_name = f"target_{idx + 1:03d}"
                    file_name = raw_name
                    if file_name in used_filenames:
                        file_name = f"{idx + 1:03d}_{raw_name}"
                    used_filenames.add(file_name)

                    with open(os.path.join(updated_dir, f"{file_name}.json"), "w", encoding="utf-8") as f:
                        json.dump(updated_json, f, ensure_ascii=False, indent=2)

                results_by_index[idx] = (
                    f"[{idx + 1:03d}] وضعیت: {result} | جهت: {addr_used['direction']} ({addr_used['distance_m']}m) | "
                    f"مختصات: ({addr_used['lat']}, {addr_used['lng']}) | "
                    f"پلاک: {addr_used['plaque']} - واحد: {addr_used['unit']} | لینک: {url}"
                )
            except Exception as e:
                stats["error_fetch"] += 1
                results_by_index[idx] = f"[{idx + 1:03d}] وضعیت: exception ({e}) | لینک: {url}"

            stats["completed"] += 1
            if progress_state is not None:
                progress_state.update(stats)

    for idx in sorted(results_by_index.keys()):
        address_report_lines.append(results_by_index[idx])

    with open(os.path.join(updated_dir, "_addresses_report.txt"), "w", encoding="utf-8") as f:
        f.write("\n".join(address_report_lines))

    if progress_state is not None:
        progress_state["stage"] = "در حال فشرده‌سازی فایل خروجی..."

    final_zip_base = os.path.join(session_dir, "Updated_Accounts_Data")
    final_zip_path = shutil.make_archive(final_zip_base, 'zip', updated_dir)

    return (final_zip_path, template_data, stats), api.request_logs, None


# ==============================================================================
# رابط کاربری پنل مدیریت پروکسی (بدون نیاز به Admin ID)
# ==============================================================================
def build_panel_text() -> str:
    stats = proxy_manager.get_stats()
    last_check_str = stats["last_check"] if stats["last_check"] else "هنوز تست نشده"
    mode_str = "پروکسی فعال ✅" if stats["total"] > 0 else "بدون پروکسی (اتصال مستقیم ⚠️)"

    return (
        "⚙️ **پنل مدیریت پروکسی**\n\n"
        f"📡 وضعیت اتصال: {mode_str}\n"
        f"📦 تعداد کل پروکسی‌ها: `{stats['total']}`\n"
        f"🟢 سالم روی اکالا: `{stats['healthy']}`\n"
        f"🔴 خراب / بلاک روی اکالا: `{stats['dead']}`\n"
        f"⚪ تست‌نشده: `{stats['untested']}`\n"
        f"🕒 آخرین تست: `{last_check_str}`\n\n"
        "از دکمه‌های زیر برای مدیریت یا تست پروکسی‌ها روی اکالا استفاده کنید:"
    )


def build_panel_keyboard() -> InlineKeyboardMarkup:
    stats = proxy_manager.get_stats()
    rows = [
        [
            InlineKeyboardButton(text="➕ افزودن پروکسی", callback_data="proxy_add"),
            InlineKeyboardButton(text="🔄 جایگزینی لیست", callback_data="proxy_replace"),
        ],
        [
            InlineKeyboardButton(text="🔍 چکر پروکسی (تست روی اکالا)", callback_data="proxy_check"),
        ],
        [
            InlineKeyboardButton(text="📋 دانلود / لیست پروکسی‌ها", callback_data="proxy_list"),
        ],
    ]
    if stats["dead"] > 0:
        rows.append([
            InlineKeyboardButton(
                text=f"🧹 حذف پروکسی‌های خراب ({stats['dead']})",
                callback_data="proxy_clean_dead"
            )
        ])
    if stats["total"] > 0:
        rows.append([
            InlineKeyboardButton(text="🗑 حذف همه پروکسی‌ها", callback_data="proxy_clear_confirm"),
        ])
    rows.append([
        InlineKeyboardButton(text="🔄 بروزرسانی پنل", callback_data="proxy_panel"),
    ])
    return InlineKeyboardMarkup(inline_keyboard=rows)


def build_cancel_keyboard() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="❌ انصراف و بازگشت به پنل", callback_data="proxy_cancel")]
    ])


async def safe_edit_message(message: Message, text: str, reply_markup=None, parse_mode=None):
    try:
        await message.edit_text(text, reply_markup=reply_markup, parse_mode=parse_mode)
    except TelegramBadRequest:
        pass
    except Exception:
        pass


# ==============================================================================
# اجرای پردازش دسته‌ای لینک‌های اکانت
# ==============================================================================
async def execute_batch_session(message: Message, urls: list[str]):
    unique_urls = list(dict.fromkeys(urls))

    if len(unique_urls) < 2:
        await message.answer("خطا: لطفاً حداقل ۲ لینک (یک الگو و حداقل یک هدف) ارسال کنید.")
        return

    template_url = unique_urls[0]
    target_urls = unique_urls[1:]
    proxy_count = proxy_manager.get_stats()["total"]
    proxy_note = f"🌐 پروکسی فعال: {proxy_count} عدد" if proxy_count > 0 else "⚠️ بدون پروکسی (اتصال مستقیم)"

    msg = await message.answer(
        f"⏳ پردازش آغاز شد...\n"
        f"{proxy_note}\n"
        f"👥 تعداد کل اکانت‌های هدف: {len(target_urls)}"
    )

    session_id = str(uuid.uuid4())
    session_dir = os.path.join(SESSION_BASE_DIR, session_id)
    os.makedirs(session_dir, exist_ok=True)

    progress_state = {
        "total_targets": len(target_urls),
        "completed": 0,
        "success": 0,
        "error_fetch": 0,
        "error_address": 0,
        "error_cart": 0,
        "error_token": 0,
        "store_name": "...",
        "stage": "در حال شروع..."
    }

    task = asyncio.create_task(
        asyncio.to_thread(process_all_links, session_dir, template_url, target_urls, progress_state)
    )

    last_snapshot = None
    while not task.done():
        await asyncio.sleep(3.0)
        if task.done():
            break
        comp = progress_state.get("completed", 0)
        total = progress_state.get("total_targets", len(target_urls))
        stage = progress_state.get("stage", "")
        snapshot = (stage, comp, progress_state.get("success", 0))

        if snapshot != last_snapshot:
            last_snapshot = snapshot
            if comp > 0:
                text = (
                    f"⏳ {stage}\n\n"
                    f"🏪 فروشگاه: {progress_state.get('store_name', '...')}\n"
                    f"📊 پیشرفت: {comp} از {total}\n"
                    f"🟢 موفق: {progress_state.get('success', 0)} | "
                    f"🔴 خطا: {comp - progress_state.get('success', 0)}"
                )
            else:
                text = (
                    f"⏳ {stage}\n"
                    f"{proxy_note}\n"
                    f"👥 تعداد کل اهداف: {total}"
                )
            await safe_edit_message(msg, text)

    result_data, logs, error_msg = await task

    log_file_path = os.path.join(session_dir, "debug_report.txt")
    if logs:
        with open(log_file_path, "w", encoding="utf-8") as f:
            f.write("\n".join(logs))

    if error_msg:
        await safe_edit_message(msg, error_msg)
        if os.path.exists(log_file_path):
            await message.answer_document(document=FSInputFile(log_file_path), caption="فایل گزارش خطاها (Debug Log)")
        shutil.rmtree(session_dir, ignore_errors=True)
        return

    final_zip_path, template_data, stats = result_data
    try:
        await msg.delete()
    except Exception:
        pass

    total_qty = sum(item['quantity'] for item in template_data['items'])

    report_text = (
        "✅ گزارش عملکرد همگام‌سازی و مدیریت آدرس‌ها:\n\n"
        f"🏪 فروشگاه: {template_data.get('store_name', template_data['store_id'])}\n"
        f"📍 شعاع جابجایی ایمن: حداکثر {template_data.get('safe_max_m', MAX_OFFSET_METERS):.0f} متر (پلاک و واحد متغیر)\n"
        f"🛒 اقلام مرجع: {len(template_data['items'])} مدل (مجموع: {total_qty} عدد)\n\n"
        f"👥 تعداد کل اهداف: {stats['total_targets']}\n"
        f"🟢 موفق: {stats['success']}\n"
        f"🔴 خطای دریافت از لینک: {stats['error_fetch']}\n"
        f"🔴 خطای ثبت آدرس: {stats['error_address']}\n"
        f"🔴 خطای افزودن کالا: {stats['error_cart']}\n"
        f"🔴 خطای احراز هویت / توکن: {stats['error_token']}\n\n"
        "فایل ZIP اکانت‌ها (همراه با گزارش مختصات و پلاک هر اکانت) و فایل Debug پیوست شدند."
    )

    await message.answer_document(document=FSInputFile(final_zip_path), caption=report_text)
    if os.path.exists(log_file_path):
        await message.answer_document(document=FSInputFile(log_file_path), caption="گزارش کامل درخواست‌ها و پاسخ‌های سرور (Debug Log)")

    shutil.rmtree(session_dir, ignore_errors=True)


# ==============================================================================
# هندلرهای دستورات و دکمه‌های پنل
# ==============================================================================
@router.message(Command("start"))
async def cmd_start(message: Message):
    user_id = message.from_user.id if message.from_user else message.chat.id
    USER_INPUT_STATE.pop(user_id, None)

    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="⚙️ باز کردن پنل مدیریت پروکسی", callback_data="proxy_panel")]
    ])

    await message.answer(
        "سیستم همگام‌سازی سبد خرید و مدیریت هوشمند آدرس‌ها فعال است.\n\n"
        "لطفاً لیست لینک‌های خود (مثلاً ۱۵۰ اکانت) را در یک یا چند پیام پیاپی یا در قالب فایل `.txt` بفرستید.\n\n"
        "🟢 نکات مهم:\n"
        "• **اولین لینک** به عنوان اکانت **مرجع (الگو)** شناخته می‌شود.\n"
        "• برای هر اکانت هدف، موقعیت نقشه در شعاع ایمن جابجا شده و **پلاک و واحد غیرتکراری** ثبت می‌شود.\n"
        "• برای تنظیم و تست پروکسی‌ها روی اکالا از دکمه زیر یا دستور `/panel` استفاده کنید.",
        reply_markup=kb,
        parse_mode="Markdown"
    )


@router.message(Command("panel"))
async def cmd_panel(message: Message):
    user_id = message.from_user.id if message.from_user else message.chat.id
    USER_INPUT_STATE.pop(user_id, None)
    await message.answer(build_panel_text(), reply_markup=build_panel_keyboard(), parse_mode="Markdown")


@router.callback_query(F.data == "proxy_panel")
async def cb_proxy_panel(callback: CallbackQuery):
    user_id = callback.from_user.id
    USER_INPUT_STATE.pop(user_id, None)
    await callback.answer()
    await safe_edit_message(
        callback.message,
        build_panel_text(),
        reply_markup=build_panel_keyboard(),
        parse_mode="Markdown"
    )


@router.callback_query(F.data == "proxy_cancel")
async def cb_proxy_cancel(callback: CallbackQuery):
    user_id = callback.from_user.id
    USER_INPUT_STATE.pop(user_id, None)
    await callback.answer("عملیات لغو شد.")
    await safe_edit_message(
        callback.message,
        build_panel_text(),
        reply_markup=build_panel_keyboard(),
        parse_mode="Markdown"
    )


@router.callback_query(F.data == "proxy_add")
async def cb_proxy_add(callback: CallbackQuery):
    user_id = callback.from_user.id
    USER_INPUT_STATE[user_id] = "add_proxies"
    await callback.answer()
    await safe_edit_message(
        callback.message,
        "➕ **افزودن پروکسی**\n\n"
        "پروکسی‌های خود را (هر خط یک پروکسی) به صورت **متن** یا فایل **`.txt`** ارسال کنید.\n\n"
        "فرمت‌های پشتیبانی‌شده:\n"
        "`http://user:pass@ip:port`\n"
        "`socks5://user:pass@ip:port`\n"
        "`ip:port:user:pass`\n"
        "`ip:port`",
        reply_markup=build_cancel_keyboard(),
        parse_mode="Markdown"
    )


@router.callback_query(F.data == "proxy_replace")
async def cb_proxy_replace(callback: CallbackQuery):
    user_id = callback.from_user.id
    USER_INPUT_STATE[user_id] = "replace_proxies"
    await callback.answer()
    await safe_edit_message(
        callback.message,
        "🔄 **جایگزینی کامل لیست پروکسی**\n\n"
        "لیست جدید پروکسی‌ها را به صورت **متن** یا فایل **`.txt`** ارسال کنید.\n"
        "⚠️ تمام پروکسی‌های قبلی حذف شده و لیست جدید جایگزین می‌شود.",
        reply_markup=build_cancel_keyboard(),
        parse_mode="Markdown"
    )


@router.callback_query(F.data == "proxy_list")
async def cb_proxy_list(callback: CallbackQuery):
    proxies = proxy_manager.get_all()
    if not proxies:
        await callback.answer("هیچ پروکسی‌ای ثبت نشده است.", show_alert=True)
        return

    await callback.answer("در حال ارسال لیست پروکسی‌ها...")
    temp_path = os.path.join(SESSION_BASE_DIR, f"proxies_list_{uuid.uuid4().hex[:8]}.txt")
    try:
        with open(temp_path, "w", encoding="utf-8") as f:
            f.write("\n".join(proxies))
        await callback.message.answer_document(
            document=FSInputFile(temp_path, filename="proxies.txt"),
            caption=f"📋 لیست کامل پروکسی‌ها ({len(proxies)} عدد)"
        )
    finally:
        if os.path.exists(temp_path):
            os.remove(temp_path)


@router.callback_query(F.data == "proxy_clean_dead")
async def cb_proxy_clean_dead(callback: CallbackQuery):
    removed, remaining = proxy_manager.remove_dead_proxies()
    if removed > 0:
        await callback.answer(f"🧹 {removed} پروکسی خراب حذف شد. باقی‌مانده: {remaining}", show_alert=True)
    else:
        await callback.answer("پروکسی خرابی برای حذف وجود ندارد.", show_alert=True)

    await safe_edit_message(
        callback.message,
        build_panel_text(),
        reply_markup=build_panel_keyboard(),
        parse_mode="Markdown"
    )


@router.callback_query(F.data == "proxy_clear_confirm")
async def cb_proxy_clear_confirm(callback: CallbackQuery):
    await callback.answer()
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [
            InlineKeyboardButton(text="✅ بله، همه حذف شوند", callback_data="proxy_clear_yes"),
            InlineKeyboardButton(text="❌ انصراف", callback_data="proxy_panel"),
        ]
    ])
    await safe_edit_message(
        callback.message,
        "⚠️ آیا مطمئن هستید که می‌خواهید **تمام پروکسی‌ها** را حذف کنید؟",
        reply_markup=kb,
        parse_mode="Markdown"
    )


@router.callback_query(F.data == "proxy_clear_yes")
async def cb_proxy_clear_yes(callback: CallbackQuery):
    proxy_manager.clear_proxies()
    await callback.answer("🗑 تمام پروکسی‌ها حذف شدند.", show_alert=True)
    await safe_edit_message(
        callback.message,
        build_panel_text(),
        reply_markup=build_panel_keyboard(),
        parse_mode="Markdown"
    )


@router.callback_query(F.data == "proxy_check_report")
async def cb_proxy_check_report(callback: CallbackQuery):
    if not LAST_CHECK_REPORT_LINES:
        await callback.answer("گزارش تستی موجود نیست. ابتدا چکر را اجرا کنید.", show_alert=True)
        return

    await callback.answer("در حال ارسال گزارش چکر...")
    temp_path = os.path.join(SESSION_BASE_DIR, f"proxy_check_report_{uuid.uuid4().hex[:8]}.txt")
    try:
        with open(temp_path, "w", encoding="utf-8") as f:
            f.write("\n".join(LAST_CHECK_REPORT_LINES))
        await callback.message.answer_document(
            document=FSInputFile(temp_path, filename="okala_proxy_check_report.txt"),
            caption="📄 گزارش کامل تست پروکسی‌ها روی اکالا"
        )
    finally:
        if os.path.exists(temp_path):
            os.remove(temp_path)


@router.callback_query(F.data == "proxy_check")
async def cb_proxy_check(callback: CallbackQuery):
    global PROXY_CHECK_RUNNING, LAST_CHECK_REPORT_LINES

    proxies = proxy_manager.get_all()
    if not proxies:
        await callback.answer("ابتدا از بخش افزودن پروکسی، لیست پروکسی را وارد کنید.", show_alert=True)
        return

    if PROXY_CHECK_RUNNING:
        await callback.answer("⏳ چکر پروکسی هم‌اکنون در حال اجراست...", show_alert=True)
        return

    PROXY_CHECK_RUNNING = True
    await callback.answer("🔍 تست پروکسی‌ها روی اکالا شروع شد...")

    total = len(proxies)
    progress_state = {"checked": 0, "total": total, "healthy": 0, "dead": 0}

    await safe_edit_message(
        callback.message,
        f"🔍 **در حال تست پروکسی‌ها روی سرور اکالا...**\n\n"
        f"📊 پیشرفت: `0` از `{total}`\n"
        f"🟢 سالم: `0` | 🔴 خراب/بلاک: `0`",
        parse_mode="Markdown"
    )

    try:
        start_time = time.perf_counter()
        task = asyncio.create_task(
            asyncio.to_thread(check_all_proxies_okala, proxies, progress_state)
        )

        last_checked = -1
        while not task.done():
            await asyncio.sleep(2.0)
            if task.done():
                break
            checked = progress_state["checked"]
            if checked != last_checked:
                last_checked = checked
                await safe_edit_message(
                    callback.message,
                    f"🔍 **در حال تست پروکسی‌ها روی سرور اکالا...**\n\n"
                    f"📊 پیشرفت: `{checked}` از `{total}`\n"
                    f"🟢 سالم: `{progress_state['healthy']}` | 🔴 خراب/بلاک: `{progress_state['dead']}`",
                    parse_mode="Markdown"
                )

        healthy_results, dead_results = await task
        elapsed_sec = time.perf_counter() - start_time

        # ذخیره گزارش برای دانلود
        report_lines = [
            f"گزارش تست پروکسی‌ها روی اکالا ({datetime.now().strftime('%Y-%m-%d %H:%M:%S')})",
            f"تعداد کل: {total} | سالم: {len(healthy_results)} | خراب/بلاک: {len(dead_results)}",
            "=" * 70,
            "\n--- پروکسی‌های سالم (مرتب‌شده بر اساس سرعت) ---"
        ]
        for r in healthy_results:
            report_lines.append(f"[OK] {r['latency_ms']}ms | {r['reason']} | {r['proxy']}")

        report_lines.append("\n--- پروکسی‌های خراب یا بلاک روی اکالا ---")
        for r in dead_results:
            report_lines.append(f"[FAIL] {r['reason']} | {r['proxy']}")

        LAST_CHECK_REPORT_LINES = report_lines

        avg_ping_line = ""
        if healthy_results:
            avg_ms = sum(r["latency_ms"] for r in healthy_results) // len(healthy_results)
            best_ms = healthy_results[0]["latency_ms"]
            avg_ping_line = f"⚡ بهترین پینگ: `{best_ms}ms` | میانگین: `{avg_ms}ms`\n"

        result_rows = []
        if dead_results:
            result_rows.append([
                InlineKeyboardButton(
                    text=f"🧹 حذف پروکسی‌های خراب ({len(dead_results)})",
                    callback_data="proxy_clean_dead"
                )
            ])
        result_rows.append([
            InlineKeyboardButton(text="📄 دانلود گزارش کامل تست", callback_data="proxy_check_report"),
            InlineKeyboardButton(text="🔄 تست مجدد", callback_data="proxy_check"),
        ])
        result_rows.append([
            InlineKeyboardButton(text="🔙 بازگشت به پنل", callback_data="proxy_panel"),
        ])

        await safe_edit_message(
            callback.message,
            f"✅ **تست پروکسی‌ها روی اکالا به پایان رسید** ({elapsed_sec:.1f} ثانیه)\n\n"
            f"📦 کل تست‌شده: `{total}`\n"
            f"🟢 سالم و فعال روی اکالا: `{len(healthy_results)}`\n"
            f"🔴 خراب / بلاک روی اکالا: `{len(dead_results)}`\n"
            f"{avg_ping_line}\n"
            "پروکسی‌های سالم به صورت خودکار در اولویت ساخت سبد قرار گرفتند.",
            reply_markup=InlineKeyboardMarkup(inline_keyboard=result_rows),
            parse_mode="Markdown"
        )
    finally:
        PROXY_CHECK_RUNNING = False


# ==============================================================================
# دریافت فایل (.txt) و پیام‌های متنی (پروکسی یا لینک اکانت‌ها)
# ==============================================================================
async def _handle_proxy_input(message: Message, raw_text: str, mode: str):
    user_id = message.from_user.id if message.from_user else message.chat.id
    parsed = parse_proxies_text(raw_text)

    if not parsed:
        await message.answer(
            "❌ هیچ پروکسی معتبری در ورودی یافت نشد.\n"
            "لطفاً با فرمت صحیح ارسال کنید یا دکمه انصراف را بزنید.",
            reply_markup=build_cancel_keyboard()
        )
        return

    USER_INPUT_STATE.pop(user_id, None)

    if mode == "replace_proxies":
        total = proxy_manager.replace_proxies(parsed)
        status_msg = f"✅ لیست پروکسی‌ها جایگزین شد.\n📦 تعداد کل پروکسی‌های فعلی: `{total}`"
    else:
        added, total = proxy_manager.add_proxies(parsed)
        status_msg = (
            f"✅ `{added}` پروکسی جدید اضافه شد (موارد تکراری حذف شدند).\n"
            f"📦 تعداد کل پروکسی‌ها: `{total}`"
        )

    await message.answer(
        f"{status_msg}\n\n{build_panel_text()}",
        reply_markup=build_panel_keyboard(),
        parse_mode="Markdown"
    )


@router.message(F.document)
async def handle_document_links(message: Message, bot: Bot):
    if not message.document or not message.document.file_name or not message.document.file_name.lower().endswith(".txt"):
        return

    user_id = message.from_user.id if message.from_user else message.chat.id
    state = USER_INPUT_STATE.get(user_id)

    file_info = await bot.get_file(message.document.file_id)
    temp_path = os.path.join(SESSION_BASE_DIR, f"upload_{uuid.uuid4().hex}.txt")
    await bot.download_file(file_info.file_path, destination=temp_path)
    try:
        with open(temp_path, "r", encoding="utf-8", errors="ignore") as f:
            content = f.read()
    finally:
        if os.path.exists(temp_path):
            os.remove(temp_path)

    if state in ("add_proxies", "replace_proxies"):
        await _handle_proxy_input(message, content, state)
        return

    urls = re.findall(r'(https?://\S+)', content)
    await execute_batch_session(message, urls)


@router.message(F.text)
async def handle_links_message(message: Message):
    user_id = message.from_user.id if message.from_user else message.chat.id
    state = USER_INPUT_STATE.get(user_id)

    # اگر کاربر در حالت وارد کردن پروکسی در پنل است
    if state in ("add_proxies", "replace_proxies"):
        await _handle_proxy_input(message, message.text, state)
        return

    urls = re.findall(r'(https?://\S+)', message.text)
    if not urls:
        return

    # ادغام پیام‌های پیاپی تلگرام در بازه کوتاه ۱.۲ ثانیه برای پاسخ سریع‌تر
    if user_id not in USER_BATCH_BUFFERS:
        USER_BATCH_BUFFERS[user_id] = {
            "urls": [],
            "message": message,
            "task": None
        }

    USER_BATCH_BUFFERS[user_id]["urls"].extend(urls)
    USER_BATCH_BUFFERS[user_id]["message"] = message

    existing_task = USER_BATCH_BUFFERS[user_id].get("task")
    if existing_task and not existing_task.done():
        existing_task.cancel()

    async def _delayed_run():
        await asyncio.sleep(1.2)
        batch = USER_BATCH_BUFFERS.pop(user_id, None)
        if batch and batch["urls"]:
            await execute_batch_session(batch["message"], batch["urls"])

    USER_BATCH_BUFFERS[user_id]["task"] = asyncio.create_task(_delayed_run())


async def main():
    if not BOT_TOKEN:
        raise ValueError("متغیر محیطی BOT_TOKEN تنظیم نشده است.")
    bot = Bot(token=BOT_TOKEN)
    dp = Dispatcher()
    dp.include_router(router)
    await bot.delete_webhook(drop_pending_updates=True)
    await dp.start_polling(bot)


if __name__ == "__main__":
    asyncio.run(main())
