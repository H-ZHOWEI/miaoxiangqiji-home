# 定时截图组升级版：支持普通脚本、脚本组、截图流程组
import tkinter as tk
from tkinter import ttk, simpledialog, messagebox, filedialog
import sys
import json
import time
import threading
import ctypes
from ctypes import wintypes
import numpy as np
import cv2
from pynput import mouse, keyboard
from pynput.mouse import Controller as MouseController
from pynput.keyboard import Controller as KeyboardController, Key, KeyCode
from threading import Lock, Event
from PIL import Image, ImageGrab, ImageTk  # 需要安装Pillow库
from queue import Queue
import pygetwindow as gw  # 用于获取窗口信息
from datetime import datetime, timedelta
import calendar
import os
import shutil
import subprocess
import urllib.request
import ssl
import random
from pathlib import Path

# 手机联动模块（电脑 <-> 手机 云端信箱双向通信）
try:
    import phone_link as _phone_link
except Exception as _pl_import_err:
    _phone_link = None
    print("phone_link 模块加载失败：%s" % _pl_import_err)

# ==================== 版本与在线更新 ====================
# 每次发布新版本时：① 更新 APP_VERSION ② 同步更新仓库根目录 latest.json 的
# version / changelog ③ 重新打包 exe 并上传（含 latest.json）
APP_VERSION = "1.10.8"

# ==================== 保持唤醒（防止空闲自动锁屏 / 息屏 / 睡眠） ====================
# 任务运行时调用 SetThreadExecutionState，告诉 Windows「用户仍在使用」，
# 从而阻止因空闲而自动锁屏 / 关屏 / 睡眠。注意：这无法穿透手动 Win+L 的
# 真正锁屏（那是 Winlogon 安全桌面，任何普通程序都无法操作）。
ES_CONTINUOUS = 0x80000000
ES_SYSTEM_REQUIRED = 0x00000001
ES_DISPLAY_REQUIRED = 0x00000002


def _set_thread_execution_state(flags):
    """调用 user32.SetThreadExecutionState，非 Windows 或缺函数时静默返回 None。"""
    try:
        fn = ctypes.windll.user32.SetThreadExecutionState
        fn.argtypes = [wintypes.DWORD]
        fn.restype = wintypes.DWORD
        return fn(flags)
    except Exception:
        return None

# 版本信息源：依次尝试。gh-proxy 国内加速镜像放首位（直连最快，海外也可达），
# raw 直连次之（海外无代理环境用），GitHub API 兜底
_RAW_INFO_URL = ("https://raw.githubusercontent.com/H-ZHOWEI/miaoxiangqiji-home/"
                 "main/latest.json")
UPDATE_INFO_URLS = (
    "https://gh-proxy.com/" + _RAW_INFO_URL,
    _RAW_INFO_URL,
    "https://api.github.com/repos/H-ZHOWEI/miaoxiangqiji-home/contents/latest.json",
)


def _version_tuple(v):
    """把 '1.2.3' 转成可比较的元组 (1, 2, 3)；非数字段按 0 处理。"""
    try:
        parts = str(v).strip().lstrip("vV").split(".")
        return tuple(int(p) if p.strip().isdigit() else 0 for p in parts)
    except Exception:
        return (0,)


def _is_win7_build():
    """判断当前 exe 是否为 Win7 兼容版（按 exe 文件名判断）。"""
    try:
        if not getattr(sys, "frozen", False):
            return False
        return "win7" in Path(sys.executable).stem.lower()
    except Exception:
        return False


def _app_portable_base():
    """软件文件夹：打包后为 exe 所在目录，开发运行为脚本所在目录。"""
    try:
        if getattr(sys, "frozen", False):
            return Path(sys.executable).resolve().parent
        return Path(__file__).resolve().parent
    except Exception:
        return Path.cwd()


def _format_cloud_time(value):
    """把云端 ISO 时间戳（UTC）转成本地时间「MM-DD HH:MM」，失败原样截断。"""
    if not value:
        return ""
    try:
        from datetime import datetime as _dt
        s = str(value).replace("Z", "+00:00")
        t = _dt.fromisoformat(s)
        if t.tzinfo is not None:
            t = t.astimezone()
        return t.strftime("%m-%d %H:%M")
    except Exception:
        return str(value)[:16]


def _center_window(win, parent=None, w=None, h=None):
    """把 Toplevel 窗口居中到「父窗口」中央（父窗口通常最大化=铺满屏幕）。
    调用时机：geometry("宽x高") 之后；会从当前 geometry 解析尺寸，也可用 w/h 覆盖。
    """
    try:
        win.update_idletasks()
        geo = win.geometry()
        # geo 形如 "780x560+100+80"
        size_part = geo.split('+')[0].split('-')[0]
        cur_w, cur_h = [int(v) for v in size_part.split('x')[:2]]
        width = int(w) if w is not None else cur_w
        height = int(h) if h is not None else cur_h
        # 优先相对父窗口居中；否则相对屏幕
        if parent is not None:
            try:
                px, py = parent.winfo_rootx(), parent.winfo_rooty()
                pw, ph = parent.winfo_width(), parent.winfo_height()
            except Exception:
                px = py = pw = ph = 0
        else:
            px = py = pw = ph = 0
        if pw <= 1 or ph <= 1:
            pw, ph = win.winfo_screenwidth(), win.winfo_screenheight()
            px = py = 0
        x = px + (pw - width) // 2
        y = py + (ph - height) // 2
        x = max(0, min(x, win.winfo_screenwidth() - width))
        y = max(0, min(y, win.winfo_screenheight() - height))
        win.geometry("%dx%d+%d+%d" % (width, height, x, y))
    except Exception:
        pass


def _clean_child_env_for_relaunch():
    """重启新版 exe 前清理环境变量：PyInstaller 单文件程序会设置 _MEIPASS2/
    _PYI_* 等变量，子进程继承后会误以为自己已在解压目录里、跳过解压，
    父进程一退出临时目录被删，新进程就会报
    「couldn't read file ...\\Temp\\_MEIxxxxx\\... no such file or directory」。
    （v1.1.2 更新后自动重启闪退即此原因）"""
    env = os.environ.copy()
    for key in list(env.keys()):
        if key.upper().startswith(("_MEI", "_PYI")):
            env.pop(key, None)
    return env


_INSTANCE_MUTEX_NAME = "Local\\MiaoXiangQiJi_InstanceMutex"
_instance_mutex_handle = None


def _detect_other_instance():
    """检测是否已有另一个本程序实例在运行（只用于记录提示，不阻止启动）。

    软件被重复打开（例如更新后旧实例没退干净、或误双击两次）时，
    两个进程各自跑一份定时任务，同一个任务就会被执行两遍。
    """
    global _instance_mutex_handle
    if sys.platform != "win32":
        return False
    try:
        k32 = ctypes.windll.kernel32
        _instance_mutex_handle = k32.CreateMutexW(None, False, _INSTANCE_MUTEX_NAME)
        return k32.GetLastError() == 183  # ERROR_ALREADY_EXISTS
    except Exception:
        return False


class _DownloadStalled(Exception):
    """下载停滞信号：当前源长时间无进展，应换下一个源。"""


def _download_file_adaptive(urls, dest, progress_cb=None, cancel=None,
                            stall_seconds=15.0):
    """多源自适应下载：
    - 依次尝试候选源；用 Range 续传已下载部分，换源不丢进度
    - 单源 stall_seconds 内无进展 → 视为停滞，自动换下一个源
    - progress_cb(done_bytes, total_bytes, speed_bps) 汇报进度与实时速度
    - 全部源失败 → 抛出最后一个异常
    """
    dest = Path(dest)
    if cancel is None:
        cancel = Event()
    last_err = None
    url_cycle = list(urls) * 3  # 全部源都停滞过一轮后还有机会再轮一遍
    attempted = 0
    for url in url_cycle:
        if cancel.is_set():
            raise InterruptedError("用户取消")
        if attempted >= len(urls) * 2:
            break  # 防止无限轮
        attempted += 1
        try:
            done = dest.stat().st_size if dest.exists() else 0
            headers = {"User-Agent": "MiaoXiangQiJi-Updater"}
            if done:
                headers["Range"] = f"bytes={done}-"
            # 读超时收紧到停滞阈值附近：卡住的连接尽快失败换源，
            # 而不是等满 30 秒 socket 超时
            rt = max(8, min(30, stall_seconds + 2))
            with _open_url(url, timeout=rt, headers=headers) as r:
                status_code = getattr(r, "status", 200)
                if done and status_code != 206:
                    done = 0  # 服务器不支持续传，从头来
                total = int(r.headers.get("Content-Length") or 0) + done
                t_last = time.time()
                got_last = done
                speed = 0.0
                with open(dest, "ab" if done else "wb") as f:
                    while True:
                        if cancel.is_set():
                            raise InterruptedError("用户取消")
                        if time.time() - t_last > stall_seconds:
                            raise _DownloadStalled(url)  # 长时间无进展 → 换源
                        chunk = r.read(262144)
                        if not chunk:
                            break
                        f.write(chunk)
                        done += len(chunk)
                        now = time.time()
                        if now - t_last > 0.5:
                            speed = (done - got_last) / (now - t_last)
                            t_last, got_last = now, done
                            if progress_cb:
                                try:
                                    progress_cb(done, total, speed)
                                except Exception:
                                    pass
                if total and done < total:
                    raise _DownloadStalled(url)
                return dest  # 下载完成
        except InterruptedError:
            raise
        except Exception as e:
            last_err = e
            time.sleep(0.3)
    raise last_err or RuntimeError("所有下载源均失败")


def _pending_changelog_path(base=None):
    return (base or _app_portable_base()) / "update_pending.json"


def write_pending_changelog(version, text, base=None):
    """更新替换 exe 前写入：新版本首次启动时据此弹窗展示『本次更新内容』。"""
    try:
        with open(_pending_changelog_path(base), "w", encoding="utf-8") as f:
            json.dump({"version": str(version), "changelog": str(text or "")},
                      f, ensure_ascii=False, indent=1)
        return True
    except Exception:
        return False


def read_pending_changelog(base=None):
    try:
        with open(_pending_changelog_path(base), "r", encoding="utf-8") as f:
            d = json.load(f)
        return str(d.get("version", "")), str(d.get("changelog", ""))
    except Exception:
        return None, None


def clear_pending_changelog(base=None):
    try:
        _pending_changelog_path(base).unlink(missing_ok=True)
    except Exception:
        pass


_OPENER_CACHE = {}


def _make_update_ssl_context(secure=True):
    """构造更新请求用的 SSL 上下文。

    secure=True ：优先用 certifi 自带根证书（Win7 系统证书库太旧时也能严格
                  校验），没有 certifi 就用默认校验。
    secure=False：不校验证书，仅供 Win7 严格校验失败后回退；下载后有 SHA256
                  完整性校验兜底，不会因此装进被篡改的文件。
    """
    try:
        if not secure:
            ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
            ctx.check_hostname = False
            ctx.verify_mode = ssl.CERT_NONE
            return ctx
        try:
            import certifi
            return ssl.create_default_context(cafile=certifi.where())
        except Exception:
            return ssl.create_default_context()
    except Exception:
        return None


def _get_update_opener(direct=True, secure=True):
    """按「直连/走代理」×「严格/兼容证书」组合缓存 opener。"""
    key = (bool(direct), bool(secure))
    opener = _OPENER_CACHE.get(key)
    if opener is None:
        handlers = []
        if direct:
            # gh-proxy 等国内加速源直连远快于走 VPN
            handlers.append(urllib.request.ProxyHandler({}))
        ctx = _make_update_ssl_context(secure)
        if ctx is not None:
            handlers.append(urllib.request.HTTPSHandler(context=ctx))
        opener = urllib.request.build_opener(*handlers)
        _OPENER_CACHE[key] = opener
    return opener


def _get_direct_opener():
    """兼容旧调用：绕过系统代理 + 严格校验证书的 opener。"""
    return _get_update_opener(direct=True, secure=True)


def _open_url(url, timeout=15, headers=None):
    """打开更新相关 URL。

    顺序：直连严格 → 直连兼容 → 代理严格 → 代理兼容。
    Win7 的 Python 3.8 没有 certifi，系统根证书又旧，严格校验会报
    CERTIFICATE_VERIFY_FAILED；此时自动改用兼容通道，用户无感。
    """
    hdrs = {"User-Agent": "MiaoXiangQiJi-Updater"}
    if headers:
        hdrs.update(headers)
    last_err = None
    for direct, secure in ((True, True), (True, False),
                           (False, True), (False, False)):
        try:
            req = urllib.request.Request(url, headers=hdrs)
            return _get_update_opener(direct, secure).open(req, timeout=timeout)
        except Exception as e:
            last_err = e
    raise last_err


def _fetch_latest_release_info(timeout=10):
    """读取最新版本信息 latest.json：{version, changelog, exe_url,
    exe_url_win7}。多个源依次尝试（国内网络 raw 直连常不可达，走加速镜像）。

    v1.10.8：每次请求附唯一时间戳参数并要求不缓存，绕过 GitHub raw
    (max-age=300) / gh-proxy CDN 缓存，避免刚发版时误报「已是最新版本」。
    """
    last_err = None
    cache_buster = str(int(time.time() * 1000)) + str(random.randint(100, 999))
    for base_url in UPDATE_INFO_URLS:
        sep = "&" if "?" in base_url else "?"
        url = f"{base_url}{sep}_t={cache_buster}"
        try:
            with _open_url(url, timeout=timeout,
                           headers={"Accept": "application/vnd.github+json",
                                    "Cache-Control": "no-cache, no-store",
                                    "Pragma": "no-cache"}) as r:
                data = r.read().decode("utf-8")
            info = json.loads(data)
            # GitHub API 返回 base64 包裹的文件内容
            if isinstance(info, dict) and info.get("encoding") == "base64":
                import base64
                info = json.loads(
                    base64.b64decode(info.get("content", "")).decode("utf-8"))
            if isinstance(info, dict) and info.get("version"):
                return info
        except Exception as e:
            last_err = e
    raise last_err or RuntimeError("无法获取版本信息")


def _pick_exe_url(info):
    """按当前 exe 版本（普通版/Win7 版）选择对应的下载地址。"""
    url = info.get("exe_url_win7") if _is_win7_build() else None
    return url or info.get("exe_url") or ""


def _pick_exe_urls(info):
    """下载地址候选列表：国内加速镜像优先（直连快）→ 直连 raw 兜底。"""
    url = _pick_exe_url(info)
    if not url:
        return []
    return ["https://gh-proxy.com/" + url, url]


def _pick_exe_sha256(info):
    """按当前 exe 版本（普通版/Win7 版）选择对应的 SHA256 校验值（可为空）。"""
    key = "exe_sha256_win7" if _is_win7_build() else "exe_sha256"
    val = str(info.get(key) or "").strip().lower()
    if len(val) == 64 and all(c in "0123456789abcdef" for c in val):
        return val
    return None


def _verify_sha256(path, expected_hex):
    """分块计算文件 SHA256 并与期望值比对；I/O 出错一律视为不匹配。"""
    import hashlib
    try:
        h = hashlib.sha256()
        with open(path, "rb") as f:
            for chunk in iter(lambda: f.read(1048576), b""):
                h.update(chunk)
        return h.hexdigest().lower() == expected_hex
    except Exception:
        return False


def get_dpi_scaling():
    try:
        user32 = ctypes.windll.user32
        hwnd = user32.GetForegroundWindow()
        dpi = ctypes.windll.user32.GetDpiForWindow(hwnd)
        return dpi / 96.0
    except:
        return 1.0


def set_dpi_awareness():
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(2)  # 设置DPI感知为系统级别
        return True
    except:
        try:
            ctypes.windll.user32.SetProcessDPIAware()  # 回退到旧版API
            return True
        except:
            return False


# ---------- 文本输入（Win32 SendInput，不占用系统剪贴板） ----------
INPUT_KEYBOARD = 1
KEYEVENTF_KEYUP = 0x0002
KEYEVENTF_UNICODE = 0x0004

try:
    from ctypes import wintypes

    _ULONG_PTR = ctypes.POINTER(ctypes.c_ulong)

    class _KEYBDINPUT(ctypes.Structure):
        _fields_ = [
            ("wVk", wintypes.WORD), ("wScan", wintypes.WORD),
            ("dwFlags", wintypes.DWORD), ("time", wintypes.DWORD),
            ("dwExtraInfo", _ULONG_PTR),
        ]

    class _MOUSEINPUT(ctypes.Structure):
        _fields_ = [
            ("dx", wintypes.LONG), ("dy", wintypes.LONG),
            ("mouseData", wintypes.DWORD), ("dwFlags", wintypes.DWORD),
            ("time", wintypes.DWORD), ("dwExtraInfo", _ULONG_PTR),
        ]

    class _HARDWAREINPUT(ctypes.Structure):
        _fields_ = [
            ("uMsg", wintypes.DWORD), ("wParamL", wintypes.WORD), ("wParamH", wintypes.WORD),
        ]

    class _INPUTUNION(ctypes.Union):
        _fields_ = [("mi", _MOUSEINPUT), ("ki", _KEYBDINPUT), ("hi", _HARDWAREINPUT)]

    class _INPUT(ctypes.Structure):
        _fields_ = [("type", wintypes.DWORD), ("union", _INPUTUNION)]

    _SENDINPUT_READY = True
except Exception:
    _SENDINPUT_READY = False


def _make_key_input(scan=0, flags=0, vk=0):
    inp = _INPUT()
    inp.type = INPUT_KEYBOARD
    inp.union = _INPUTUNION(
        ki=_KEYBDINPUT(wVk=vk, wScan=scan, dwFlags=flags, time=0, dwExtraInfo=None))
    return inp


def send_unicode_text(text, per_char_delay=0.008):
    """
    直接向系统发送 Unicode 字符（支持中文、emoji），不需要剪贴板。
    返回 True 表示全部发送成功。
    """
    if not _SENDINPUT_READY:
        return False
    text = str(text or "")
    if not text:
        return True
    user32 = ctypes.windll.user32
    for ch in text:
        if ch in ("\n", "\r"):
            seq = [_make_key_input(vk=0x0D), _make_key_input(flags=KEYEVENTF_KEYUP, vk=0x0D)]
        elif ch == "\t":
            seq = [_make_key_input(vk=0x09), _make_key_input(flags=KEYEVENTF_KEYUP, vk=0x09)]
        else:
            # 超出 BMP 的字符（如 emoji）拆成代理对，由系统自行组合
            raw = ch.encode("utf-16-le", errors="ignore")
            units = [int.from_bytes(raw[i:i + 2], "little") for i in range(0, len(raw), 2)]
            seq = []
            for unit in units:
                seq.append(_make_key_input(scan=unit, flags=KEYEVENTF_UNICODE))
                seq.append(_make_key_input(scan=unit, flags=KEYEVENTF_UNICODE | KEYEVENTF_KEYUP))
        if not seq:
            continue
        arr = (_INPUT * len(seq))(*seq)
        sent = user32.SendInput(len(seq), arr, ctypes.sizeof(_INPUT))
        if sent != len(seq):
            return False
        if per_char_delay:
            time.sleep(per_char_delay)
    return True


def imread_unicode(image_path, flags=cv2.IMREAD_COLOR):
    """读取图片，支持含中文/非 ASCII 字符的路径。

    OpenCV 的 imread 在 Windows 上读不了中文路径（静默返回 None），
    这里改用 numpy.fromfile + imdecode，保证软件文件夹叫任何名字
    （如「喵想奇记」）或拷到别的电脑后，截图都能正常识别。"""
    try:
        data = np.fromfile(str(image_path), dtype=np.uint8)
        if data.size:
            img = cv2.imdecode(data, flags)
            if img is not None:
                return img
    except Exception:
        pass
    return cv2.imread(str(image_path), flags)  # 兜底：非文件路径等场景


class DPIScaler:
    def __init__(self):
        self.scale_factor = 1.0
        self.root = tk.Tk()
        self.root.withdraw()
    
    def get_scaling_factor(self):
        try:
            self.scale_factor = self.root.call('tk', 'scaling')
            return self.scale_factor / 1.3333  # 修正Windows的缩放因子计算
        except:
            return 1.0


class EventType:
    KEYBOARD = "keyboard"
    MOUSE = "mouse"


# ---------- 用户配置（跨会话保存） ----------
DEFAULT_SCHEDULER_COUNTDOWN = 3  # 定时任务默认启动倒计时（秒）
LOG_MAX_LINES = 1500  # 执行日志最多保留的行数，超出后自动裁剪最旧内容


def get_config_dir():
    """返回用户配置文件目录（与定时任务配置同目录）。"""
    try:
        if sys.platform == "win32":
            base = Path(os.environ.get("APPDATA", str(Path.home()))) / "MiaoXiangQiJi"
        else:
            base = Path.home() / ".config" / "miaoxiang_qiji"
        base.mkdir(parents=True, exist_ok=True)
        return base
    except Exception:
        return Path.home()


APP_SETTINGS_FILE = get_config_dir() / "app_settings.json"


def load_app_settings():
    try:
        if APP_SETTINGS_FILE.exists():
            data = json.loads(APP_SETTINGS_FILE.read_text(encoding="utf-8"))
            if isinstance(data, dict):
                return data
    except Exception:
        pass
    return {}


def save_app_settings(settings):
    try:
        APP_SETTINGS_FILE.write_text(
            json.dumps(settings, ensure_ascii=False, indent=2), encoding="utf-8")
        return True
    except Exception:
        return False


# ---------- 键盘按键解析（截图流程的键盘操作） ----------
KEY_ACTION = "键盘按键"
TEXT_ACTION = "输入文本"
MOUSE_ACTIONS = [
    "左键单击", "左键双击", "右键单击", "右键双击", "中键单击",
    "左键按下", "左键释放", "右键按下", "右键释放", "仅移动鼠标",
    "滚轮下滚", "滚轮上滚",
]
SCROLL_ACTIONS = ("滚轮下滚", "滚轮上滚")
SCREENSHOT_ACTIONS = MOUSE_ACTIONS + [KEY_ACTION, TEXT_ACTION]

KEY_TOKEN_ALIASES = {
    "ctrl": Key.ctrl, "control": Key.ctrl, "ctl": Key.ctrl,
    "ctrl_l": Key.ctrl_l, "ctrl_r": Key.ctrl_r, "左ctrl": Key.ctrl_l, "右ctrl": Key.ctrl_r,
    "alt": Key.alt, "alt_l": Key.alt_l, "alt_r": Key.alt_r, "altgr": Key.alt_gr,
    "shift": Key.shift, "shift_l": Key.shift_l, "shift_r": Key.shift_r,
    "win": Key.cmd, "windows": Key.cmd, "cmd": Key.cmd, "meta": Key.cmd,
    "cmd_l": Key.cmd_l, "cmd_r": Key.cmd_r,
    "enter": Key.enter, "return": Key.enter, "回车": Key.enter, "确认": Key.enter,
    "tab": Key.tab, "制表": Key.tab,
    "esc": Key.esc, "escape": Key.esc, "退出": Key.esc,
    "space": Key.space, "空格": Key.space,
    "backspace": Key.backspace, "退格": Key.backspace,
    "delete": Key.delete, "del": Key.delete, "删除": Key.delete,
    "insert": Key.insert, "ins": Key.insert, "插入": Key.insert,
    "home": Key.home, "end": Key.end,
    "pageup": Key.page_up, "page_up": Key.page_up, "pgup": Key.page_up,
    "pagedown": Key.page_down, "page_down": Key.page_down, "pgdn": Key.page_down,
    "up": Key.up, "上": Key.up, "↑": Key.up,
    "down": Key.down, "下": Key.down, "↓": Key.down,
    "left": Key.left, "左": Key.left, "←": Key.left,
    "right": Key.right, "右": Key.right, "→": Key.right,
    "capslock": Key.caps_lock, "caps_lock": Key.caps_lock,
    "numlock": Key.num_lock, "num_lock": Key.num_lock,
    "scrolllock": Key.scroll_lock, "scroll_lock": Key.scroll_lock,
    "printscreen": Key.print_screen, "print_screen": Key.print_screen,
    "pause": Key.pause, "menu": Key.menu,
    "plus": KeyCode.from_char("+"),
}

for _i in range(1, 21):
    _fkey = getattr(Key, f"f{_i}", None)
    if _fkey is not None:
        KEY_TOKEN_ALIASES[f"f{_i}"] = _fkey


def resolve_key_token(token):
    """把用户输入的按键名解析成 pynput 按键对象；无法识别时返回 None。"""
    if token is None:
        return None
    raw = str(token).strip()
    if not raw:
        return None
    low = raw.lower()
    if low in KEY_TOKEN_ALIASES:
        return KEY_TOKEN_ALIASES[low]
    if len(raw) == 1:
        return KeyCode.from_char(raw)
    return None


def parse_key_sequence(combo):
    """
    解析按键组合/序列字符串。
    组合用 + 连接（如 ctrl+shift+s）；多个动作可用逗号或空格分隔（如 tab, enter）。
    返回 [ [按键对象, ...], ... ]，每一步是一组需要同时按下的键。
    """
    combo = str(combo or "").strip()
    if not combo:
        return []
    # 支持 ctrl++ 这种“加号键”的写法
    normalized = combo.replace("++", "+plus+")
    steps = []
    for chunk in normalized.replace("，", ",").split(","):
        chunk = chunk.strip()
        if not chunk:
            continue
        tokens = [t for t in chunk.split("+") if t.strip()]
        keys = [resolve_key_token(t) for t in tokens]
        if not keys or any(k is None for k in keys):
            # 只要有无法识别的键名，就视为整条无效，避免只按下修饰键的“半截操作”
            return []
        steps.append(keys)
    return steps


class Tooltip:
    def __init__(self, widget, text):
        self.widget = widget
        self.text = text
        self.tip_window = None
        self.widget.bind("<Enter>", self.show_tip)
        self.widget.bind("<Leave>", self.hide_tip)
        self.drag_data = {'item': None, 'index': None}
    
    def show_tip(self, event=None):
        """显示提示"""
        if self.tip_window:
            return
        x, y, _, _ = self.widget.bbox("insert")
        x += self.widget.winfo_rootx() + 25
        y += self.widget.winfo_rooty() + 25
        
        self.tip_window = tk.Toplevel(self.widget)
        self.tip_window.wm_overrideredirect(True)
        self.tip_window.wm_geometry(f"+{x}+{y}")
        
        label = tk.Label(self.tip_window, text=self.text, justify=tk.LEFT,
                         background="#ffffe0", relief=tk.SOLID, borderwidth=1,
                         font=("微软雅黑", 10))
        label.pack()
    
    def hide_tip(self, event=None):
        """隐藏提示"""
        if self.tip_window:
            self.tip_window.destroy()
        self.tip_window = None


class ImageMatcher:
    def __init__(self):
        self.method = cv2.TM_CCOEFF_NORMED
        self.min_match_value = 0.5  # 默认匹配阈值
        self.screenshot_queue = Queue()
        self.active = False
        self.lock = Lock()
        self.current_target = None
        self.match_found = Event()
        self.window_title = None
        self.window_rect = None
    
    def set_target(self, image_path, threshold=0.5):
        with self.lock:
            self.current_target = {
                'image':     imread_unicode(image_path, cv2.IMREAD_COLOR),
                'threshold': threshold,
                'path':      image_path
            }
            self.min_match_value = threshold
            self.match_found.clear()
    
    def start(self, window_title=None):
        self.active = True
        self.window_title = window_title
        threading.Thread(target=self._capture_loop, daemon=True).start()
        threading.Thread(target=self._match_loop, daemon=True).start()
    
    def stop(self):
        self.active = False
    
    def _capture_loop(self):
        while self.active:
            try:
                # 获取指定窗口
                if self.window_title:
                    windows = gw.getWindowsWithTitle(self.window_title)
                    if windows:
                        win = windows[0]
                        if win.isMinimized:
                            continue
                        self.window_rect = (win.left, win.top, win.width, win.height)
                        screenshot = ImageGrab.grab(bbox=self.window_rect)
                    else:
                        # 如果找不到窗口，捕获整个屏幕
                        screenshot = ImageGrab.grab()
                        self.window_rect = None
                else:
                    # 捕获整个屏幕
                    screenshot = ImageGrab.grab()
                    self.window_rect = None
                
                # 转换为OpenCV格式
                screenshot_cv = cv2.cvtColor(np.array(screenshot), cv2.COLOR_RGB2BGR)
                
                # 添加到队列
                if self.screenshot_queue.qsize() < 3:  # 限制队列大小
                    self.screenshot_queue.put(screenshot_cv)
                
                time.sleep(0.3)  # 控制捕获频率
            except Exception as e:
                print(f"截图捕获错误: {str(e)}")
                time.sleep(1)
    
    def _match_loop(self):
        while self.active:
            try:
                if self.screenshot_queue.empty() or not self.current_target:
                    time.sleep(0.1)
                    continue
                
                screenshot = self.screenshot_queue.get()
                target = self.current_target['image']
                
                # 如果目标图像比屏幕截图大，跳过
                if target.shape[0] > screenshot.shape[0] or target.shape[1] > screenshot.shape[1]:
                    continue
                
                # 模板匹配
                result = cv2.matchTemplate(screenshot, target, self.method)
                min_val, max_val, min_loc, max_loc = cv2.minMaxLoc(result)
                
                # 检查是否找到匹配
                if max_val >= self.min_match_value:
                    self.match_found.set()
                    # 清空队列，避免重复触发
                    while not self.screenshot_queue.empty():
                        self.screenshot_queue.get()
            except Exception as e:
                print(f"图像匹配错误: {str(e)}")
                time.sleep(0.5)


class ScriptRecorder:
    """
    工业级录制器（稳定版）
    特性：
    - 完整记录所有键盘/鼠标事件
    - 支持 Ctrl/Shift/Alt 组合键
    - 不丢事件、不吞键
    - 统一 key 规范化
    """
    
    def __init__(self, dpi_scale=1.0):
        self.dpi_scale = dpi_scale
        
        self.events = []
        self.start_time = None
        
        self.mouse_listener = None
        self.keyboard_listener = None
        
        self.is_recording = False
        
        # 当前按下的修饰键状态（工业级关键）
        self.modifiers = {
            "ctrl":  False,
            "alt":   False,
            "shift": False
        }
        
        # 当前按下的普通键集合（防止重复释放）
        self.pressed_keys = set()
        
        # 线程锁（防止回调冲突）
        self.lock = Lock()
    
    # =========================
    # 启动 / 停止
    # =========================
    
    def start_recording(self):
        with self.lock:
            self.events = []
            self.start_time = time.time()
            self.is_recording = True
            self.pressed_keys.clear()
            
            self.modifiers = {
                "ctrl":  False,
                "alt":   False,
                "shift": False
            }
        
        self.mouse_listener = mouse.Listener(
            on_move=self.on_move,
            on_click=self.on_click,
            on_scroll=self.on_scroll
        )
        self.mouse_listener.start()
        
        self.keyboard_listener = keyboard.Listener(
            on_press=self.on_press,
            on_release=self.on_release
        )
        self.keyboard_listener.start()
    
    def stop_recording(self):
        if not self.is_recording:
            return None
        
        self.is_recording = False
        
        if self.mouse_listener:
            self.mouse_listener.stop()
        
        if self.keyboard_listener:
            self.keyboard_listener.stop()
        
        # 强制释放残留按键（工业级一致性）
        with self.lock:
            for k in list(self.pressed_keys):
                self._push("keyboard", ("release", k))
            self.pressed_keys.clear()
        
        return self.events
    
    # =========================
    # 事件记录核心
    # =========================
    
    def _push(self, event_type, event):
        timestamp = time.time() - self.start_time
        self.events.append((timestamp, event_type, event))
    
    # =========================
    # 鼠标
    # =========================
    
    def on_move(self, x, y):
        if not self.is_recording:
            return
        self._push("mouse", ("move", (x / self.dpi_scale, y / self.dpi_scale)))
    
    def on_click(self, x, y, button, pressed):
        if not self.is_recording:
            return
        self._push(
            "mouse",
            ("click", (
                x / self.dpi_scale,
                y / self.dpi_scale,
                button.name,
                pressed
            ))
        )
    
    def on_scroll(self, x, y, dx, dy):
        if not self.is_recording:
            return
        self._push(
            "mouse",
            ("scroll", (
                x / self.dpi_scale,
                y / self.dpi_scale,
                dx,
                dy
            ))
        )
    
    # =========================
    # 键盘（工业核心）
    # =========================
    
    def on_press(self, key):
        if not self.is_recording:
            return
        
        key_name = self._normalize_key(key)
        if key_name == "unknown":
            return
        
        # 先更新修饰键状态，确保 Ctrl+C / Ctrl+V 等组合键状态正确。
        if key_name == "ctrl":
            self.modifiers["ctrl"] = True
        elif key_name == "alt":
            self.modifiers["alt"] = True
        elif key_name == "shift":
            self.modifiers["shift"] = True
        
        # 防止系统按键自动重复导致重复 press。
        if key_name not in self.pressed_keys:
            self.pressed_keys.add(key_name)
            self._push("keyboard", ("press", self._format_key_output(key_name)))
    
    def on_release(self, key):
        if not self.is_recording:
            return
        
        key_name = self._normalize_key(key)
        if key_name == "unknown":
            return
        
        # 先记录 release，再清除修饰键状态，保持完整的组合键事件顺序。
        if key_name in self.pressed_keys:
            self.pressed_keys.remove(key_name)
            self._push("keyboard", ("release", self._format_key_output(key_name)))
        
        if key_name == "ctrl":
            self.modifiers["ctrl"] = False
        elif key_name == "alt":
            self.modifiers["alt"] = False
        elif key_name == "shift":
            self.modifiers["shift"] = False
    
    # =========================
    # Key 统一标准化
    # =========================
    
    def _normalize_key(self, key):
        """
        将 pynput 按键统一转换为可保存、可回放的字符串。

        Windows 在 Ctrl 按下时，字符键的 char 可能变成控制字符，
        例如 Ctrl+C 可能得到 '\x03'，Ctrl+V 可能得到 '\x16'。
        因此优先使用虚拟键码 VK 还原 A-Z 和 0-9。
        """
        
        # 左右修饰键统一名称，避免录制与回放不一致。
        if key in (keyboard.Key.ctrl_l, keyboard.Key.ctrl_r):
            return "ctrl"
        if key in (keyboard.Key.alt_l, keyboard.Key.alt_r, keyboard.Key.alt_gr):
            return "alt"
        if key in (keyboard.Key.shift_l, keyboard.Key.shift_r):
            return "shift"
        
        # 其他特殊键，如 enter、tab、esc、f1 等。
        if isinstance(key, keyboard.Key):
            return key.name
        
        vk = getattr(key, "vk", None)
        
        # Windows 虚拟键码：A-Z 为 65-90，统一保存为小写字符。
        if vk is not None and 65 <= vk <= 90:
            return chr(vk).lower()
        
        # 主键盘数字 0-9。
        if vk is not None and 48 <= vk <= 57:
            return chr(vk)
        
        char = getattr(key, "char", None)
        if char:
            # Ctrl+A-Z 有时会被 pynput 表示为 ASCII 控制字符 1-26。
            if len(char) == 1 and 1 <= ord(char) <= 26:
                return chr(ord("a") + ord(char) - 1)
            return char.lower() if len(char) == 1 else char
        
        # 无法按字符表示的键保留 VK，供播放器使用 KeyCode.from_vk 回放。
        if vk is not None:
            return f"vk_{vk}"
        
        return "unknown"
    
    # =========================
    # 输出格式统一（关键）
    # =========================
    
    def _format_key_output(self, key_name):
        """
        工业级输出结构：
        统一保证 replay 可解析
        """
        
        # 虚拟键
        if key_name.startswith("vk_"):
            return key_name
        
        # 单字符
        if len(key_name) == 1:
            return key_name
        
        # 特殊键
        return key_name


class ScriptPlayer:
    def __init__(self, dpi_scale=1.0, app=None):  # 新增app参数
        self.dpi_scale = dpi_scale  # 添加当前DPI缩放属性
        self.app = app  # 保存应用实例引用
        self.mouse_controller = MouseController()
        self.keyboard_controller = KeyboardController()
        self.is_playing = False
        self.should_stop = False
        self.paused = False
        self.pause_flag = threading.Event()
        self.pause_condition = threading.Condition()
        self.interrupt_flag = False  # 新增中断标志
        self.current_script = None  # 当前执行的脚本名称
    
    def pause_execution(self):
        with self.pause_condition:
            self.paused = True
    
    def resume_execution(self):
        with self.pause_condition:
            self.paused = False
            self.pause_condition.notify_all()
    
    def interrupt(self):
        """中断当前脚本的执行"""
        self.interrupt_flag = True
        self.should_stop = True
    
    def play_events(self, events, speed=1, repeat=1, progress_callback=None):
        self._thread = threading.current_thread()
        self.is_playing = True
        self.should_stop = False
        self.interrupt_flag = False  # 重置中断标志
        total_repeats = repeat
        
        try:
            for current_repeat in range(total_repeats):
                if self.should_stop or self.interrupt_flag:
                    break
                
                prev_time = 0
                for i, (timestamp, event_type, event) in enumerate(events):
                    with self.pause_condition:
                        while self.paused and not self.should_stop and not self.interrupt_flag:
                            self.pause_condition.wait()
                    
                    # 检查是否被中断
                    if self.interrupt_flag:
                        self.app.log_message(f"脚本被中断: {self.current_script}")
                        break
                    
                    # 进度更新（每个事件）
                    if progress_callback and callable(progress_callback):
                        try:
                            progress_callback(1)
                        except Exception as e:
                            if self.app:
                                self.app.log_message(f"进度回调错误: {str(e)}")
                    
                    # 延迟控制
                    delay = max(0, (timestamp - prev_time) / speed)
                    if delay > 0:
                        time.sleep(delay)
                    
                    # 执行事件
                    if event_type == EventType.MOUSE:
                        self.handle_mouse_event(event)
                    elif event_type == EventType.KEYBOARD:
                        self.handle_keyboard_event(event)
                    
                    prev_time = timestamp
                    
                    if self.should_stop or self.interrupt_flag:
                        break
        finally:
            self.is_playing = False
            self.interrupt_flag = False
    
    def stop(self):
        """新增安全停止方法"""
        self.should_stop = True
        self.is_playing = False
        if self._thread and self._thread.is_alive():
            try:
                self._thread.join(timeout=0.5)
            except RuntimeError:
                pass
    
    # 在 ScriptPlayer 类中修改 handle_mouse_event 方法
    def handle_mouse_event(self, event):
        action, data = event
        try:
            if action == 'move':
                x, y = data
                scaled_x = int(x * self.dpi_scale + 0.5)  # 四舍五入
                scaled_y = int(y * self.dpi_scale + 0.5)
                self.mouse_controller.position = (scaled_x, scaled_y)
            elif action == 'click':
                x, y, button, pressed = data
                scaled_x = int(x * self.dpi_scale + 0.5)
                scaled_y = int(y * self.dpi_scale + 0.5)
                self.mouse_controller.position = (scaled_x, scaled_y)
                btn = getattr(mouse.Button, button)
                if pressed:
                    self.mouse_controller.press(btn)
                else:
                    self.mouse_controller.release(btn)
            elif action == 'scroll':
                x, y, dx, dy = data
                scaled_x = int(x * self.dpi_scale + 0.5)
                scaled_y = int(y * self.dpi_scale + 0.5)
                self.mouse_controller.position = (scaled_x, scaled_y)
                self.mouse_controller.scroll(int(dx), int(dy))
        except Exception as e:
            if self.app:
                self.app.log_message(f"鼠标事件执行出错: {str(e)}")
    
    def handle_keyboard_event(self, event):
        action, key = event
        key = self.parse_key(key)
        # 标记为“软件自己发出的按键”，避免被按键触发监听误判成用户按键
        if self.app:
            try:
                self.app.set_synthetic_input(True)
            except Exception:
                pass
        try:
            if action == 'press':
                self.keyboard_controller.press(key)
            elif action == 'release':
                self.keyboard_controller.release(key)
        finally:
            if self.app:
                try:
                    self.app.set_synthetic_input(False)
                except Exception:
                    pass
    
    def parse_key(self, key_str):
        if key_str is None:
            return Key.unknown
        try:
            special_mapping = {
                'cmd':              Key.cmd,
                'cmd_r':            Key.cmd_r,
                'ctrl':             Key.ctrl,
                'ctrl_r':           Key.ctrl_r,
                'media_play_pause': Key.media_play_pause
            }
            if key_str in special_mapping:
                return special_mapping[key_str]
            # 处理虚拟键码
            if key_str.startswith('vk_'):
                vk = int(key_str.split('_')[1])
                return KeyCode.from_vk(vk)
            # 处理Key的名称（例如：将'Key.shift'转换为Key.shift）
            if key_str.startswith('Key.'):
                key_name = key_str[4:]
                return Key[key_name]
            # 尝试直接获取Key
            try:
                return Key[key_str]
            except KeyError:
                # 尝试作为字符处理
                return KeyCode.from_char(key_str)
        except Exception as e:
            if self.app:
                self.app.log_message(f"解析按键失败：{key_str} - {str(e)}")
            return Key.unknown


# ---------- 截图顺序点击引擎（第二种操作模式） ----------
class ScreenshotClickEngine:
    """截图流程引擎：支持任务组、普通节点、分支节点，以及每次重复前重新识别。"""
    
    def __init__(self, app):
        self.app = app
        self.groups = []
        self.active_group_name = "默认组"
        self.current_index = 0
        self.running = False
        self.thread = None
        self.lock = Lock()
        # 防死机：单步（一次识别操作）最长等待时间，超过则自动停止当前任务。
        # 默认 3 分钟：长时间识别不到目标时必须尽快让出运行状态，否则定时任务会被一直挡住。
        self.step_timeout_seconds = 180.0
        # 绝对兜底：即使把单步超时设成 0（关闭），或分支节点因反复命中不断重置计时，
        # 单个节点最多也只跑 10 分钟，绝不会永远占着 running 状态。
        self.hard_step_timeout_seconds = 600.0
        # v1.10.2：抓屏异常日志折叠 + 连续失败快速停止。
        # 旧版每次抓屏失败都写一条红字，而失败后每 0.2 秒重试一次，几秒就刷屏几百条。
        self._grab_error_last_log = 0.0     # 上次输出抓屏异常的时间
        self._grab_error_hidden = 0        # 自上次输出后折叠掉的异常次数
        self._grab_fail_streak = 0         # 连续抓屏失败次数（成功抓屏即清零）
        self.grab_fail_limit = 15          # 连续 15 次失败（约 3 秒）自动停止，给明确中文原因
        # 整组循环次数：一次启动里把任务列表从头到尾跑几遍
        self.run_times = 1
        self._loop_base = 0
        self._loop_total = 0
        # 命中计数：配置了“命中目标”的任务每成功执行一次记 1 次，达到目标后整个流程自动停止
        self.hit_count = 0
        # 连续跳过自动停止：连续 N 个分支节点超时未命中则自动停止（0 = 关闭）
        self.max_skip_streak = 10
        self._skip_streak = 0      # 连续未命中轮数：用于自适应加滚的格数递增，只有分支命中才清零
        self._stop_streak = 0      # 自动停止计数：分支未命中 +1，滚动成功视为有进展会清零

        # 拟人化输入（随机抖动）：默认全部关闭，开启后让点击位置/节奏更接近真人。
        # 注意：仅改变输入表现，不读写游戏内存、不注入进程；不能保证绕过任何反作弊检测。
        self.jitter_enabled = False
        self.jitter_px = 2          # 点击位置随机偏移半径（像素）
        self.jitter_delay_ms = 300  # 等待时间随机抖动幅度（±毫秒）
        self.jitter_press_ms = 30   # 按下到松开的随机时长基准（毫秒）
        self.jitter_move_steps = 0  # 鼠标分段移动步数（0 = 瞬间移动）

        # 暂停/继续（供手机/其他电脑远程控制）：暂停时冻结截图流程，停止时能唤醒。
        self.paused = False
        self.pause_condition = threading.Condition()
        
        # 截图数据保存在 exe（或脚本）旁边的 screenshot_click 文件夹，
        # 这样把整个软件文件夹拷到别的电脑时，创建的截图组会一起带走
        if getattr(sys, "frozen", False):
            portable_base = Path(sys.executable).resolve().parent
        else:
            portable_base = Path(__file__).resolve().parent
        self.data_dir = portable_base / "screenshot_click"
        self.image_dir = self.data_dir / "images"
        self.save_file = self.data_dir / "tasks.json"
        try:
            self.data_dir.mkdir(parents=True, exist_ok=True)
            self.image_dir.mkdir(parents=True, exist_ok=True)
        except Exception:
            # exe 所在目录不可写（如放在受保护目录）时，退回 %APPDATA%
            if sys.platform == "win32":
                base_dir = Path(os.environ.get("APPDATA", Path.home())) / "MiaoXiangQiJi"
            else:
                base_dir = Path.home() / ".config" / "miaoxiang_qiji"
            self.data_dir = base_dir / "screenshot_click"
            self.image_dir = self.data_dir / "images"
            self.save_file = self.data_dir / "tasks.json"
            self.image_dir.mkdir(parents=True, exist_ok=True)
        # 一次性迁移：老版本把数据存在 %APPDATA%\MiaoXiangQiJi\screenshot_click，
        # 若新位置还没有数据而老位置有，自动搬过来（APPDATA 原数据保留作备份）
        try:
            if sys.platform == "win32":
                legacy_dir = Path(os.environ.get("APPDATA", Path.home())) / "MiaoXiangQiJi" / "screenshot_click"
            else:
                legacy_dir = Path.home() / ".config" / "miaoxiang_qiji" / "screenshot_click"
            legacy_file = legacy_dir / "tasks.json"
            if legacy_file.exists() and not self.save_file.exists():
                shutil.copy2(legacy_file, self.save_file)
                legacy_images = legacy_dir / "images"
                if legacy_images.exists():
                    for f in legacy_images.iterdir():
                        if f.is_file():
                            shutil.copy2(f, self.image_dir / f.name)
                try:
                    self.app.log_message(
                        f"已自动迁移截图组数据到 {self.data_dir}（原 %APPDATA% 数据保留）")
                except Exception:
                    pass
        except Exception:
            pass
        self.load_tasks()
    
    @property
    def tasks(self):
        group = self.get_active_group()
        return group["tasks"] if group else []
    
    def get_active_group(self):
        for group in self.groups:
            if group.get("name") == self.active_group_name:
                return group
        if self.groups:
            self.active_group_name = self.groups[0]["name"]
            return self.groups[0]
        return None
    
    def list_groups(self):
        return [g.get("name", "未命名组") for g in self.groups]

    def get_group(self, name):
        """按组名取组对象；找不到就返回 None，绝不做隐式切换。"""
        return next((g for g in self.groups if g.get("name") == name), None)

    def get_group_loop(self, name):
        """取指定截图组自己的整组循环次数（1~9999，缺省 1）。"""
        group = self.get_group(name)
        try:
            return max(1, min(9999, int((group or {}).get("loop_times", 1) or 1)))
        except Exception:
            return 1

    def get_active_group_loop(self):
        """当前截图组自己的整组循环次数（1~9999，缺省 1）。"""
        return self.get_group_loop(self.active_group_name)

    def set_group_loop(self, name, times):
        """把整组循环次数写到「明确指定名字」的组，绝不会串写到别的组。"""
        group = self.get_group(name)
        if group is None:
            return False
        try:
            times = max(1, min(9999, int(times)))
        except Exception:
            return False
        with self.lock:
            group["loop_times"] = times
            self.save_tasks()
        return True

    def set_active_group_loop(self, times):
        """兼容旧调用：写到引擎当前激活组。"""
        return self.set_group_loop(self.active_group_name, times)
    
    def set_active_group(self, name):
        with self.lock:
            if any(g.get("name") == name for g in self.groups):
                if self.running:
                    self.stop(log=False)
                self.active_group_name = name
                self.current_index = 0
                self.save_tasks()
                return True
        return False
    
    def add_group(self, name):
        name = str(name).strip()
        if not name:
            raise ValueError("组名不能为空")
        with self.lock:
            if any(g.get("name") == name for g in self.groups):
                raise ValueError("该组名已经存在")
            self.groups.append({"name": name, "tasks": []})
            self.active_group_name = name
            self.save_tasks()
    
    def rename_group(self, old_name, new_name):
        new_name = str(new_name).strip()
        if not new_name:
            raise ValueError("组名不能为空")
        with self.lock:
            if new_name != old_name and any(g.get("name") == new_name for g in self.groups):
                raise ValueError("该组名已经存在")
            for group in self.groups:
                if group.get("name") == old_name:
                    group["name"] = new_name
                    self.active_group_name = new_name
                    self.save_tasks()
                    return True
        return False
    
    def duplicate_group(self, source_name, new_name):
        source = next((g for g in self.groups if g.get("name") == source_name), None)
        if source is None:
            raise ValueError("找不到要复制的组")
        new_name = str(new_name).strip()
        if not new_name:
            raise ValueError("新组名不能为空")
        if any(g.get("name") == new_name for g in self.groups):
            raise ValueError("该组名已经存在")
        copied_tasks = json.loads(json.dumps(source.get("tasks", []), ensure_ascii=False))
        copied = {"name": new_name, "tasks": copied_tasks}
        # 复制组时把原组的整组循环次数也一起带上
        if "loop_times" in source:
            copied["loop_times"] = source.get("loop_times", 1)
        self.groups.append(copied)
        self.active_group_name = new_name
        self.save_tasks()
    
    def remove_group(self, name):
        with self.lock:
            if len(self.groups) <= 1:
                raise ValueError("至少需要保留一个截图组")
            group = next((g for g in self.groups if g.get("name") == name), None)
            if group is None:
                return False
            paths = self._all_image_paths(group.get("tasks", []))
            self.groups.remove(group)
            self.active_group_name = self.groups[0]["name"]
            for path in paths:
                self._delete_unused_image(path)
            self.save_tasks()
            return True
    
    def run_single_task(self, group_name, task_index):
        """执行指定组中的单个任务（只执行一次），不改变引擎运行状态"""
        # 保存当前运行状态
        was_running = self.running
        if was_running:
            self.stop(log=False)
        # 切换组
        if not self.set_active_group(group_name):
            raise ValueError(f"组 {group_name} 不存在")
        tasks = self.tasks
        if task_index < 0 or task_index >= len(tasks):
            raise IndexError("任务索引超出范围")
        task = tasks[task_index]
        # 执行单个任务（直接调用 _execute_normal 或 _execute_branch）
        # 注意：_execute_normal 和 _execute_branch 是内部方法，依赖 self.running 等，但我们可以临时设置 running 为 True，执行完毕后恢复
        self.running = True  # 模拟运行状态
        try:
            if task.get("type", "normal") == "branch":
                success = self._execute_branch(task, task_index + 1, len(tasks))
            else:
                success = self._execute_normal(task, task_index + 1, len(tasks))
            # 执行完不管成功与否，都视为完成
            return success
        finally:
            self.running = False
            # 恢复之前的状态（如果之前是运行状态，需要重新启动？但这里我们只执行单次，不恢复）
            # 但为了不影响后续，我们保持停止状态
            # 如果之前是运行状态，用户可能期望继续，但这里我们只执行单次，所以不恢复运行。
    
    def _copy_image(self, image_path):
        source = Path(image_path)
        if not source.exists():
            raise FileNotFoundError(f"截图文件不存在：{source}")
        stamp = datetime.now().strftime("%Y%m%d_%H%M%S_%f")
        target = self.image_dir / f"{stamp}{source.suffix.lower()}"
        shutil.copy2(source, target)
        return str(target), source.name
    
    def add_task(self, image_path, anchor_x=None, anchor_y=None, offset_x=0, offset_y=0,
                 threshold=0.75, action="左键单击", wait_seconds=0.0, repeat_count=1,
                 key_combo="", key_text="", key_enter_after=False, scroll_notches=5,
                 stop_after_hits=0, adaptive_scroll=False, verify_click=False, insert_at=None):
        target, display_name = self._copy_image(image_path)
        node = {
            "type":         "normal", "image_path": target, "display_name": display_name,
            "anchor_x":     None if anchor_x is None else int(anchor_x),
            "anchor_y":     None if anchor_y is None else int(anchor_y),
            "offset_x":     int(offset_x), "offset_y": int(offset_y),
            "threshold":    max(0.01, min(1.0, float(threshold))),
            "action":       action, "wait_seconds": max(0.0, float(wait_seconds)),
            "repeat_count": max(1, int(repeat_count)),
            "key_combo":    str(key_combo or ""),
            "key_text":     str(key_text or ""),
            "key_enter_after": bool(key_enter_after),
            "scroll_notches": max(1, int(scroll_notches)),
            "stop_after_hits": max(0, int(stop_after_hits)),
            "adaptive_scroll": bool(adaptive_scroll),
            "verify_click": bool(verify_click)
        }
        with self.lock:
            # v1.10.6：新增时若指定了 insert_at，就插到该位置（即选中项的下一项），
            # 否则保持原来的追加到末尾。返回实际插入下标，供界面选中新项。
            if insert_at is None or insert_at < 0 or insert_at >= len(self.tasks):
                self.tasks.append(node)
                inserted_index = len(self.tasks) - 1
            else:
                self.tasks.insert(insert_at, node)
                inserted_index = insert_at
            self.save_tasks()
        return inserted_index

    def add_branch_task(self, image_paths, threshold=0.75, action="左键单击", wait_seconds=0.0):
        """旧版兼容：使用中心点，无超时（无限等待）"""
        branches_details = [{"image_path": p} for p in image_paths]
        self.add_branch_task_detailed(branches_details, threshold, action, wait_seconds, branch_timeout=0.0)
        if not image_paths:
            raise ValueError("分支节点至少需要一张截图")
        branches = []
        try:
            for path in image_paths:
                target, display_name = self._copy_image(path)
                branches.append({
                    "image_path": target, "display_name": display_name,
                    "anchor_x":   None, "anchor_y": None, "offset_x": 0, "offset_y": 0,
                    "threshold":  max(0.01, min(1.0, float(threshold))),
                    "action":     action, "wait_seconds": max(0.0, float(wait_seconds))
                })
            self.tasks.append({"type": "branch", "display_name": "条件分支", "branches": branches})
            self.save_tasks()
        except Exception:
            for branch in branches:
                self._delete_unused_image(branch.get("image_path"))
            raise
    
    def _build_branch_node(self, branches_details, threshold=0.75, action="左键单击",
                           wait_seconds=0.0, branch_timeout=0.0,
                           key_combo="", key_text="", key_enter_after=False,
                           scroll_notches=5, stop_after_hits=0, repeat_until_miss=False,
                           verify_click=False):
        """
        构建一个条件分支节点（不加入任务列表）。
        已经在截图图片目录里的图片会被原样复用（编辑分支时不重复拷贝）。
        """
        if not branches_details:
            raise ValueError("分支节点至少需要一张截图")
        branches = []
        try:
            for detail in branches_details:
                image_path = detail.get('image_path')
                if not image_path or not os.path.exists(image_path):
                    raise FileNotFoundError(f"截图文件不存在：{image_path}")
                src = Path(image_path)
                if src.parent == self.image_dir and src.exists():
                    # 编辑模式：内部图片直接复用，保留原 display_name
                    target = str(src)
                    display_name = str(detail.get('display_name') or src.name)
                else:
                    target, display_name = self._copy_image(image_path)
                with Image.open(target) as img:
                    w, h = img.size
                anchor_x = detail.get('anchor_x')
                anchor_y = detail.get('anchor_y')
                if anchor_x is None:
                    anchor_x = w // 2
                if anchor_y is None:
                    anchor_y = h // 2
                branches.append({
                    "image_path":   target,
                    "display_name": display_name,
                    "anchor_x":     int(anchor_x),
                    "anchor_y":     int(anchor_y),
                    "offset_x":     int(detail.get('offset_x', 0)),
                    "offset_y":     int(detail.get('offset_y', 0)),
                    "threshold":    max(0.01, min(1.0, float(threshold))),
                    "action":       detail.get('action') or action,
                    "wait_seconds": max(0.0, float(wait_seconds)),
                    "key_combo":    str(detail.get('key_combo', key_combo) or ""),
                    "key_text":     str(detail.get('key_text', key_text) or ""),
                    "key_enter_after": bool(detail.get('key_enter_after', key_enter_after)),
                    "scroll_notches": max(1, int(detail.get('scroll_notches', scroll_notches))),
                    "stop_after_hits": max(0, int(detail.get('stop_after_hits', stop_after_hits))),
                    "verify_click": bool(verify_click)
                })
            return {
                "type":           "branch",
                "display_name":   "条件分支",
                "branches":       branches,
                "branch_timeout": max(0.0, float(branch_timeout)),
                "repeat_until_miss": bool(repeat_until_miss),
                "verify_click": bool(verify_click)
            }
        except Exception:
            for branch in branches:
                self._delete_unused_image(branch.get("image_path"))
            raise

    def add_branch_task_detailed(self, branches_details, threshold=0.75, action="左键单击",
                                 wait_seconds=0.0, branch_timeout=0.0,
                                 key_combo="", key_text="", key_enter_after=False,
                                 scroll_notches=5, stop_after_hits=0, repeat_until_miss=False, verify_click=False):
        """
        添加条件分支任务（详细版）
        branches_details: list of dict, each dict must contain:
            - 'image_path': 截图文件路径
            - 'anchor_x' (optional): 基准点x，默认图片中心
            - 'anchor_y' (optional): 基准点y，默认图片中心
            - 'offset_x' (optional): x偏移，默认0
            - 'offset_y' (optional): y偏移，默认0
        threshold, action, wait_seconds 为全局统一参数
        branch_timeout: 等待超时秒数，0 表示无限等待
        """
        node = self._build_branch_node(
            branches_details, threshold=threshold, action=action, wait_seconds=wait_seconds,
            branch_timeout=branch_timeout, key_combo=key_combo, key_text=key_text,
            key_enter_after=key_enter_after, scroll_notches=scroll_notches,
            stop_after_hits=stop_after_hits, repeat_until_miss=repeat_until_miss,
            verify_click=verify_click)
        with self.lock:
            self.tasks.append(node)
            self.save_tasks()

    def update_branch_task(self, index, branches_details, threshold=0.75, action="左键单击",
                           wait_seconds=0.0, branch_timeout=0.0,
                           key_combo="", key_text="", key_enter_after=False,
                           scroll_notches=5, stop_after_hits=0, repeat_until_miss=False, verify_click=False):
        """就地更新一个条件分支节点（保留任务位置）；不再使用的旧截图会被自动清理。"""
        with self.lock:
            if not (0 <= index < len(self.tasks)) or self.tasks[index].get("type", "normal") != "branch":
                raise ValueError("目标位置不是条件分支节点")
            old_paths = [b.get("image_path") for b in self.tasks[index].get("branches", [])]
        node = self._build_branch_node(
            branches_details, threshold=threshold, action=action, wait_seconds=wait_seconds,
            branch_timeout=branch_timeout, key_combo=key_combo, key_text=key_text,
            key_enter_after=key_enter_after, scroll_notches=scroll_notches,
            stop_after_hits=stop_after_hits, repeat_until_miss=repeat_until_miss,
            verify_click=verify_click)
        with self.lock:
            self.tasks[index] = node
            self.save_tasks()
        # 清理旧节点中已不再被任何任务使用的截图
        for path in old_paths:
            self._delete_unused_image(path)

    def replace_task_image(self, index, new_image_path):
        """更换普通截图任务的截图文件：保留任务位置与全部设置，仅替换图片。"""
        if not new_image_path or not os.path.exists(new_image_path):
            raise FileNotFoundError(f"截图文件不存在：{new_image_path}")
        with self.lock:
            if not (0 <= index < len(self.tasks)) or self.tasks[index].get("type", "normal") != "normal":
                raise ValueError("目标位置不是普通截图任务")
            task = self.tasks[index]
            old_path = task.get("image_path")
            new_target, display_name = self._copy_image(new_image_path)
            task["image_path"] = new_target
            task["display_name"] = display_name
            self.save_tasks()
        self._delete_unused_image(old_path)

    def replace_branch_image(self, task_index, branch_index, new_image_path):
        """更换条件分支中某个候选截图的图片文件：保留锚点/偏移等设置，仅替换图片。"""
        if not new_image_path or not os.path.exists(new_image_path):
            raise FileNotFoundError(f"截图文件不存在：{new_image_path}")
        with self.lock:
            if not (0 <= task_index < len(self.tasks)) or self.tasks[task_index].get("type", "normal") != "branch":
                raise ValueError("目标位置不是条件分支节点")
            branches = self.tasks[task_index].get("branches", [])
            if not (0 <= branch_index < len(branches)):
                raise ValueError("候选截图序号超出范围")
            branch = branches[branch_index]
            old_path = branch.get("image_path")
            new_target, display_name = self._copy_image(new_image_path)
            branch["image_path"] = new_target
            branch["display_name"] = display_name
            self.save_tasks()
        self._delete_unused_image(old_path)
    
    def update_task(self, index, anchor_x=None, anchor_y=None, offset_x=0, offset_y=0,
                    threshold=0.75, action="左键单击", wait_seconds=0.0, repeat_count=1,
                    key_combo="", key_text="", key_enter_after=False, scroll_notches=5,
                    stop_after_hits=0, adaptive_scroll=False, verify_click=False):
        with self.lock:
            if not (0 <= index < len(self.tasks)) or self.tasks[index].get("type", "normal") != "normal":
                return False
            task = self.tasks[index]
            task.update({
                "anchor_x":     None if anchor_x is None else int(anchor_x),
                "anchor_y":     None if anchor_y is None else int(anchor_y),
                "offset_x":     int(offset_x), "offset_y": int(offset_y),
                "threshold":    max(0.01, min(1.0, float(threshold))),
                "action":       action, "wait_seconds": max(0.0, float(wait_seconds)),
                "repeat_count": max(1, int(repeat_count)),
                "key_combo":    str(key_combo or ""),
                "key_text":     str(key_text or ""),
                "key_enter_after": bool(key_enter_after),
                "scroll_notches": max(1, int(scroll_notches)),
                "stop_after_hits": max(0, int(stop_after_hits)),
                "adaptive_scroll": bool(adaptive_scroll),
                "verify_click": bool(verify_click)
            })
            self.save_tasks()
            return True
    
    def remove_task(self, index):
        with self.lock:
            if 0 <= index < len(self.tasks):
                task = self.tasks.pop(index)
                for path in self._all_image_paths([task]):
                    self._delete_unused_image(path)
                self.current_index = min(self.current_index, len(self.tasks))
                self.save_tasks()
    
    def move_up(self, index):
        with self.lock:
            if 1 <= index < len(self.tasks):
                self.tasks[index - 1], self.tasks[index] = self.tasks[index], self.tasks[index - 1]
                self.save_tasks()
    
    def move_down(self, index):
        with self.lock:
            if 0 <= index < len(self.tasks) - 1:
                self.tasks[index + 1], self.tasks[index] = self.tasks[index], self.tasks[index + 1]
                self.save_tasks()
    
    def clear(self):
        with self.lock:
            paths = self._all_image_paths(self.tasks)
            self.tasks.clear()
            self.current_index = 0
            for path in paths:
                self._delete_unused_image(path)
            self.save_tasks()
    
    def start(self, times=None):
        if self.running:
            self.app.log_message("截图流程已在运行")
            return
        if not self.tasks:
            self.app.log_message("当前截图组没有任务")
            return
        if times is None:
            # 整组循环次数现在跟随每个截图组各自保存（loop_times），不再全局共用
            times = self.get_active_group_loop()
        try:
            self.run_times = max(1, min(9999, int(times)))
        except Exception:
            self.run_times = 1
        self.running = True
        self.stop_reason = ""
        self.current_index = 0
        self.hit_count = 0
        self._skip_streak = 0
        self._stop_streak = 0
        self._last_click_ok = True
        self._report_progress()   # 进度条归零
        self.thread = threading.Thread(target=self._run_loop, daemon=True)
        self.thread.start()
    
    def stop(self, log=True):
        was_running = self.running
        self.running = False
        self.paused = False
        with self.pause_condition:
            self.pause_condition.notify_all()   # 暂停中也能被停止唤醒
        self.stop_reason = ""
        if log and was_running:
            self.app.log_message("截图流程已停止")
        self.app.after(0, lambda: self.app.update_screenshot_mode_status("已停止"))

    def pause(self):
        """远程暂停：冻结当前流程（在下一个等待点生效，不会打断已发出的点击）。"""
        if self.running:
            with self.pause_condition:
                self.paused = True
            self.app.log_message("截图流程已暂停（远程）")
            try:
                self.app.after(0, lambda: self.app.update_screenshot_mode_status("已暂停"))
            except Exception:
                pass
            return True
        return False

    def resume(self):
        """远程继续：解除暂停并唤醒等待线程。"""
        with self.pause_condition:
            self.paused = False
            self.pause_condition.notify_all()
        self.app.log_message("截图流程已继续（远程）")
        try:
            self.app.after(0, lambda: self.app.update_screenshot_mode_status("识别中..."))
        except Exception:
            pass

    def _wait_if_paused(self):
        """若处于暂停状态则阻塞等待，直到 resume 或 stop。返回 False 表示已被停止。"""
        with self.pause_condition:
            while self.paused and self.running:
                self.pause_condition.wait(0.2)
        return self.running

    def trigger_restart(self):
        """按键触发：立刻中断当前执行，并让当前截图组从第一个任务重新开始。"""
        threading.Thread(target=self._trigger_restart_worker, daemon=True).start()
    
    def _trigger_restart_worker(self):
        group_name = self.active_group_name
        if self.running:
            self.running = False
            worker = self.thread
            if worker and worker.is_alive() and worker is not threading.current_thread():
                worker.join(timeout=3.0)
        self.current_index = 0
        if not self.tasks:
            self.app.log_message(f"按键触发：截图组 [{group_name}] 没有任务，已忽略")
            self.app.after(0, lambda: self.app.update_screenshot_mode_status(
                f"按键触发失败：组 [{group_name}] 为空"))
            return
        self.app.log_message(f"按键触发：截图组 [{group_name}] 从头开始执行")
        self.start()
    
    def _check_step_timeout(self, started_at, task_number, total, display_name,
                            hard_started_at=None):
        """单步超时（默认 3 分钟）自动停止，防止一直卡在等截图。

        hard_started_at 是「整个节点」的绝对起点，不随命中/连点重置，
        用来挡住 repeat_until_miss 之类反复刷新计时导致的永不超时。
        """
        configured = float(getattr(self, "step_timeout_seconds", 180.0) or 0)
        hard_cap = float(getattr(self, "hard_step_timeout_seconds", 600.0) or 600.0)
        timeout = configured if configured > 0 else hard_cap
        now = time.time()
        elapsed = now - started_at
        hard_elapsed = (now - hard_started_at) if hard_started_at else 0.0
        if elapsed < timeout and hard_elapsed < hard_cap:
            return False
        if hard_elapsed >= hard_cap and elapsed < timeout:
            reason = (f"已自动停止：第 {task_number} 步「{display_name}」"
                      f"累计运行超过 {hard_cap / 60:g} 分钟（绝对兜底）")
            detail = reason
        else:
            span = f"{timeout / 60:g} 分钟" if timeout >= 60 else f"{timeout:g} 秒"
            reason = f"已超时自动停止：第 {task_number} 步「{display_name}」等待超过 {span}"
            detail = (f"防死机保护：第 {task_number}/{total} 步「{display_name}」"
                      f"连续 {span} 没有识别成功，已自动停止当前任务")
        self.stop_reason = reason
        self.app.log_message(detail)
        self.running = False
        self.app.after(0, lambda: self.app.update_screenshot_mode_status(reason))
        return True
    
    def _after_success(self, task):
        """任务成功执行后的统一处理：重置连续跳过计数，并按需累计命中数（达到目标自动停止）。

        两个计数分开（v1.1.7）：
        - _skip_streak（加滚格数）：勾选了「未命中时自动加滚」的滚动任务成功后
          不能清零——它自己成功不代表找到了目标，加滚计数只能由
          "分支节点真正命中目标"来清零，否则每轮滚动后计数归零，加滚永远不会生效。
        - _stop_streak（自动停止）：滚动成功说明页面翻动了、流程在推进，
          应当清零——「连续 10 个分支未命中自动停止」只针对真正卡死不动的情况，
          正常加滚翻页时绝不应触发。"""
        if task.get("adaptive_scroll"):
            self._stop_streak = 0   # 有进展：不累计自动停止，但保留加滚计数
        else:
            self._skip_streak = 0
            self._stop_streak = 0
        try:
            target = max(0, int(task.get("stop_after_hits", 0) or 0))
        except Exception:
            target = 0
        if target <= 0:
            return
        self.hit_count += 1
        if self.hit_count >= target:
            self.app.log_message(
                f"🎯 已达到命中目标：累计成功执行 {self.hit_count}/{target} 次，截图流程自动停止")
            self.stop_reason = f"已完成目标：累计成功执行 {target} 次"
            self.running = False

    def _report_progress(self):
        """把截图流程进度推送到主界面进度条（跨轮累计：已完成步数 / 总步数）"""
        try:
            total_tasks = len(self.tasks)
            base = int(getattr(self, "_loop_base", 0))
            grand_total = int(getattr(self, "_loop_total", 0)) or total_tasks
            done = base + max(0, min(self.current_index, total_tasks))
            pct = (done / grand_total * 100.0) if grand_total else 0.0
            detail = f"{done}/{grand_total} 步" if grand_total else ""
            app = self.app
            app.after(0, lambda p=pct, d=detail: app.update_progress(p, d))
        except Exception:
            pass

    def _run_loop(self):
        try:
            self._run_loop_body()
        finally:
            # 无论正常跑完、命中目标停止还是超时停止，都要把运行标志复位。
            # 此前"自然跑完"不会复位 running，导致定时任务一直误判
            # "当前已有自动化任务在执行"而被跳过。
            self.running = False

    def _run_loop_body(self):
        group_name = self.active_group_name
        times = max(1, int(getattr(self, "run_times", 1)))
        total_tasks = len(self.tasks)
        completed_rounds = 0
        self.app.log_message(
            f"截图流程组 [{group_name}] 开始运行" + (f"，共 {times} 轮" if times > 1 else ""))

        for round_i in range(times):
            if not self.running or not self.tasks:
                break
            if times > 1:
                self.app.log_message(f"── 第 {round_i + 1}/{times} 轮 ──")
            self.current_index = 0
            self._loop_base = round_i * total_tasks
            self._loop_total = times * total_tasks
            self._report_progress()
            finished = self._run_tasks_once(group_name)
            if finished and self.running:
                completed_rounds += 1
                if round_i < times - 1:
                    self._interruptible_wait(0.5)
            else:
                break

        if not self.tasks:
            return
        if completed_rounds >= times and self.running:
            self.app.log_message(
                f"截图流程组 [{group_name}] 已全部完成" + (f"（共 {times} 轮）" if times > 1 else ""))
            grand_total = times * total_tasks
            self.app.after(0, lambda: self.app.update_progress(100, f"{grand_total}/{grand_total} 步"))
            self.app.after(0, lambda: self.app.update_screenshot_mode_status("全部任务已完成"))
        else:
            reason = getattr(self, "stop_reason", "")
            if reason:
                self.stop_reason = ""
                self.app.after(0, lambda r=reason: self.app.update_screenshot_mode_status(r))
            else:
                self.app.after(0, lambda: self.app.update_screenshot_mode_status("已停止"))

    def _run_tasks_once(self, group_name):
        """从当前组第一个任务跑到最后一个；返回 True=正常跑完一轮，False=中途停止。"""
        while self.running:
            with self.lock:
                if self.current_index >= len(self.tasks):
                    return True
                task = json.loads(json.dumps(self.tasks[self.current_index], ensure_ascii=False))
                task_number = self.current_index + 1
                total = len(self.tasks)

            if task.get("type", "normal") == "branch":
                success = self._execute_branch(task, task_number, total)
            else:
                success = self._execute_normal(task, task_number, total)

            if not self.running:
                return False
            if success:
                with self.lock:
                    self.current_index += 1
                self._report_progress()
                self._interruptible_wait(0.3)
            else:
                time.sleep(0.2)
        return False
    
    def run_single_task(self, group_name, task_index):
        """
        执行指定组中的单个任务（只执行一次），不改变引擎的持续运行状态。
        返回 True 表示任务执行完成（无论是否成功匹配），False 表示出错。
        """
        # 保存当前运行状态
        was_running = self.running
        if was_running:
            self.stop(log=False)
        # 切换组
        if not self.set_active_group(group_name):
            raise ValueError(f"组 {group_name} 不存在")
        tasks = self.tasks
        if task_index < 0 or task_index >= len(tasks):
            raise IndexError("任务索引超出范围")
        task = tasks[task_index]
        # 临时设置 running 为 True 让内部方法可以执行
        self.running = True
        try:
            total = len(tasks)
            task_number = task_index + 1
            if task.get("type", "normal") == "branch":
                success = self._execute_branch(task, task_number, total)
            else:
                success = self._execute_normal(task, task_number, total)
            # 执行完，不论结果，都视为完成（内部已记录日志）
            return True
        except Exception as e:
            self.app.log_message(f"执行单个截图任务出错：{str(e)}")
            return False
        finally:
            self.running = False
            # 如果之前是运行状态，我们选择不自动恢复，因为单次任务执行后应该停止。
            # 如果用户希望之后继续运行整个组，需要手动点击“开始”。
    
    def _execute_normal(self, task, task_number, total):
        repeat_count = max(1, int(task.get("repeat_count", 1)))
        completed = 0
        require_disappear = False
        display_name = task.get("display_name") or "截图任务"
        step_started = time.time()
        task_started = step_started  # 绝对起点：每次命中重置 step_started 也不会失去兜底
        while self.running and completed < repeat_count:
            if self._check_step_timeout(step_started, task_number, total, display_name,
                                        hard_started_at=task_started):
                return False
            self.app.after(0, lambda n=task_number, t=total, c=completed, r=repeat_count:
            self.app.update_screenshot_mode_status(
                f"等待第 {n}/{t} 个截图：已完成 {c}/{r} 次"))
            match = self._find_on_screen(task)
            if not match:
                require_disappear = False
                time.sleep(0.2)
                continue
            if require_disappear:
                # 防止同一画面持续存在时被连续点击；必须先消失，再次出现才算下一次识别。
                time.sleep(0.2)
                continue
            if not self._execute_match(task, match, task_number, total):
                return False
            completed += 1
            step_started = time.time()
            require_disappear = completed < repeat_count
            self.app.log_message(
                f"第 {task_number}/{total} 个任务完成第 {completed}/{repeat_count} 次识别操作")
        return completed >= repeat_count
    
    def _execute_branch(self, task, task_number, total):
        branches = task.get("branches", [])
        if not branches:
            self.app.log_message(f"第 {task_number} 个分支节点没有候选截图，已跳过")
            return True
        
        names = " / ".join(b.get("display_name", "分支") for b in branches)
        # 获取超时设置（秒），0 或 None 表示无限等待
        timeout_seconds = float(task.get("branch_timeout", 0.0))
        # 命中后连续执行：点完当前画面上所有可见目标（直到超时未命中）才进入下一个任务
        repeat_until_miss = bool(task.get("repeat_until_miss", False))
        start_time = time.time()
        node_started = start_time  # 绝对起点：连点/命中会刷新 start_time，但不会刷新它
        node_hits = 0
        self._last_click_ok = True
        # 本次节点执行中“点了但没生效”的位置（可能被悬浮元素遮挡），匹配时直接跳过
        invalid_points = []

        while self.running:
            # 防死机：分支即使设为无限等待，也不能真的无限等下去
            if self._check_step_timeout(start_time, task_number, total,
                                        task.get("display_name") or "条件分支",
                                        hard_started_at=node_started):
                return False
            # 同时识别所有候选分支
            repeat_round = False
            executed_once = False
            for branch in branches:
                match = self._find_on_screen(branch)
                if match and invalid_points and self._is_blocked_match(match, invalid_points):
                    match = None  # 命中的是已确认点不动的位置（被遮挡），当作没看见
                if not match:
                    continue
                # 命中某一个分支，执行该分支的操作
                if not self._execute_match(branch, match, task_number, total):
                    return False
                if not self.running:
                    return False  # 命中目标已达成或被手动停止
                if repeat_until_miss and not getattr(self, "_last_click_ok", True):
                    # 点击无效（被遮挡等）：标记位置不再重复点，重置等待时间让超时正常触发
                    invalid_points.append((match[0], match[1], match[2], match[3]))
                    start_time = time.time()
                    repeat_round = True
                    break
                node_hits += 1
                if repeat_until_miss:
                    # 连续点击间隔：默认至少 0.3 秒，避免连点太快；
                    # 想更慢可以把该分支的「识别后等待」调大（间隔会跟随）
                    pause = max(0.3, float(branch.get("wait_seconds", 0.0) or 0))
                    if pause > 0 and not self._interruptible_wait(pause):
                        return False
                    start_time = time.time()  # 刚命中过，重新给一段完整的等待时间
                    self.app.log_message(
                        f"分支节点 {task_number}/{total} 命中：{branch.get('display_name', '截图')}"
                        f"（本节点第 {node_hits} 次），{pause:.1f} 秒后继续寻找下一个")
                    repeat_round = True
                else:
                    self.app.log_message(
                        f"分支节点 {task_number}/{total} 命中：{branch.get('display_name', '截图')}，"
                        f"执行该分支操作后进入下一任务")
                    executed_once = True
                break

            if repeat_round:
                # 分支命中目标：连续未命中计数清零，滚动任务恢复基础格数
                self._skip_streak = 0
                self._stop_streak = 0
                continue
            if executed_once:
                # 分支命中目标：连续未命中计数清零，滚动任务恢复基础格数
                self._skip_streak = 0
                self._stop_streak = 0
                return True
            
            # 检查是否超时
            if timeout_seconds > 0:
                elapsed = time.time() - start_time
                if elapsed >= timeout_seconds:
                    self._skip_streak += 1
                    self._stop_streak += 1
                    streak_limit = max(0, int(getattr(self, "max_skip_streak", 0) or 0))
                    if streak_limit > 0 and self._stop_streak >= streak_limit:
                        self.app.log_message(
                            f"分支节点 {task_number}/{total} 超时未命中，已连续跳过 {self._stop_streak} 个分支节点，自动停止")
                        self.stop_reason = f"连续 {self._stop_streak} 个分支节点未命中，已自动停止"
                        self.running = False
                        return False
                    # 防失控兜底：加滚在持续推进时上面不会停，但若累计太多轮
                    # （= 已翻了很多页）仍一次都没命中，大概率目标已不存在，
                    # 无限滚下去没有意义，这里给一个宽上限（默认 10 → 200 轮）
                    runaway = max(50, streak_limit * 20) if streak_limit > 0 else 200
                    if self._skip_streak >= runaway:
                        self.app.log_message(
                            f"分支节点 {task_number}/{total} 超时未命中，已连续加滚 {self._skip_streak} 轮仍未命中任何目标，自动停止（防失控）")
                        self.stop_reason = f"连续加滚 {self._skip_streak} 轮未命中任何目标，已自动停止"
                        self.running = False
                        return False
                    self.app.log_message(
                        f"分支节点 {task_number}/{total} 等待 {timeout_seconds:.1f} 秒未命中任何候选截图，"
                        f"已跳过该分支，继续主线下一个任务")
                    return True
                # 更新状态提示剩余等待时间
                remaining = timeout_seconds - elapsed
                self.app.after(0, lambda n=task_number, t=total, r=remaining, nm=names:
                self.app.update_screenshot_mode_status(
                    f"等待分支 {n}/{t}：{nm}（剩余 {r:.1f}s）"))
            else:
                self.app.after(0, lambda n=task_number, t=total, nm=names:
                self.app.update_screenshot_mode_status(
                    f"等待分支 {n}/{t}：{nm}（无限等待）"))
            
            time.sleep(0.15)
        
        return False
    
    def _execute_match(self, task, match, task_number, total):
        left_x, top_y, width, height, score = match
        anchor_x = task.get("anchor_x")
        anchor_y = task.get("anchor_y")
        if anchor_x is None: anchor_x = width // 2
        if anchor_y is None: anchor_y = height // 2
        click_x = int(left_x + anchor_x + task.get("offset_x", 0))
        click_y = int(top_y + anchor_y + task.get("offset_y", 0))
        # 拟人化：在目标框内给点击位置加随机偏移（默认关闭）
        jx, jy = self._jittered_point(anchor_x, anchor_y, width, height)
        click_x = int(left_x + jx + task.get("offset_x", 0))
        click_y = int(top_y + jy + task.get("offset_y", 0))
        wait_seconds = max(0.0, float(task.get("wait_seconds", 0.0)))
        if wait_seconds and not self._human_delay(wait_seconds):
            return False
        action = task.get("action", "左键单击")
        # 滚轮滚动：滚轮事件作用于鼠标所在位置，先移到屏幕中央再滚
        if action in SCROLL_ACTIONS:
            notches = max(1, int(task.get("scroll_notches", 5) or 5))
            extra = 0
            # 自适应加滚：连续 N 轮"滚完也没找到目标"时，每轮多滚 1 格；一旦分支命中目标即清零回到基础格数
            if task.get("adaptive_scroll"):
                extra = min(495, max(0, int(getattr(self, "_skip_streak", 0))))
                notches = min(500, notches + extra)
            # pynput 滚轮：正数 = 向上滚（滚轮朝上/远离身体），负数 = 向下滚
            dy = notches if action == "滚轮上滚" else -notches
            try:
                controller = self.app.player.mouse_controller
                dpi = getattr(self.app, "dpi_scale", 1.0) or 1.0
                try:
                    sw = self.app.winfo_screenwidth()
                    sh = self.app.winfo_screenheight()
                    controller.position = (int(sw / dpi / 2), int(sh / dpi / 2))
                except Exception:
                    pass
                time.sleep(0.05)
                controller.scroll(0, dy)
            except Exception as e:
                self.app.log_message(f"滚轮滚动失败：{str(e)}")
                return False
            self.app.log_message(
                f"识别成功：{task.get('display_name', '截图')}，匹配度 {score:.3f}，"
                f"滚轮{'上' if dy > 0 else '下'}滚 {notches} 格"
                + (f"（基础 {task.get('scroll_notches', 5)} 格 + 连续未命中加滚 {extra} 格）" if extra else ""))
            self._after_success(task)
            return True
        # 键盘类操作不移动鼠标，避免影响当前焦点位置
        if action in (KEY_ACTION, TEXT_ACTION):
            # 标记为软件自己发出的按键，避免触发“按键触发”监听
            try:
                self.app.set_synthetic_input(True)
            except Exception:
                pass
            try:
                ok = self._perform_keyboard_action(task)
            finally:
                try:
                    self.app.set_synthetic_input(False)
                except Exception:
                    pass
            if not ok:
                return False
            self.app.log_message(
                f"识别成功：{task.get('display_name', '截图')}，匹配度 {score:.3f}，"
                f"执行{self._describe_key_action(task)}")
            self._after_success(task)
            return True
        dpi = getattr(self.app, "dpi_scale", 1.0) or 1.0
        ctrl = self.app.player.mouse_controller
        self._move_mouse_human(ctrl, int(click_x / dpi), int(click_y / dpi))
        self._human_mouse_action(action)
        self.app.log_message(
            f"识别成功：{task.get('display_name', '截图')}，匹配度 {score:.3f}，坐标 ({click_x}, {click_y})")
        # 点击后校验：1 秒后复查，目标若仍在原位，说明点击没有生效
        #（常见原因：目标被悬浮输入栏/弹窗等遮挡，点击落在了遮挡层上）
        # 此时不计入命中次数，调用方也会把该位置标记为不可点击，避免空耗命中目标
        if task.get("verify_click") and action in ("左键单击", "左键双击", "右键单击", "右键双击", "中键单击"):
            if not self._human_delay(1.0):
                return False
            again = self._find_on_screen(task)
            same_spot = (again is not None
                         and abs(again[0] - left_x) < max(again[2], width)
                         and abs(again[1] - top_y) < max(again[3], height))
            if same_spot:
                self._last_click_ok = False
                self.app.log_message(
                    f"点击后校验：{task.get('display_name', '截图')} 1 秒后仍在原位，"
                    f"本次点击可能被悬浮元素遮挡、未生效（不计入命中次数，该位置将被跳过）")
                return True
        self._last_click_ok = True
        self._after_success(task)
        return True
    
    def _interruptible_wait(self, seconds):
        if not self._wait_if_paused():   # 暂停期间冻结，stop 可唤醒
            return False
        end_time = time.time() + max(0.0, float(seconds))
        while self.running and time.time() < end_time:
            # 等待期间若被暂停，暂停时间不计入等待（暂停结束后重新计时剩余部分）
            if self.paused:
                if not self._wait_if_paused():
                    return False
                end_time = time.time() + max(0.0, float(seconds))
                continue
            time.sleep(min(0.05, max(0.0, end_time - time.time())))
        return self.running

    # ---------- 拟人化输入（随机抖动）----------
    def _human_delay(self, seconds):
        """可中断的等待，开启抖动时在设定秒数上叠加一个随机扰动（绝不为负）。"""
        base = max(0.0, float(seconds))
        if getattr(self, "jitter_enabled", False) and base > 0:
            amp = max(0, int(getattr(self, "jitter_delay_ms", 300))) / 1000.0
            delta = random.uniform(-amp, amp)
            base = max(0.01, base + delta)
        return self._interruptible_wait(base)

    def _jittered_point(self, x, y, width, height):
        """在目标框内给点击点加随机偏移，偏移后被夹在图片范围内，避免点飞。"""
        if not getattr(self, "jitter_enabled", False):
            return x, y
        px = max(0, int(getattr(self, "jitter_px", 2)))
        if px <= 0:
            return x, y
        dx = random.randint(-px, px)
        dy = random.randint(-px, px)
        # 保证偏移后的点仍落在目标区域内
        jx = x + dx
        jy = y + dy
        if width > 0:
            jx = max(0, min(width - 1, jx))
        if height > 0:
            jy = max(0, min(height - 1, jy))
        return jx, jy

    def _move_mouse_human(self, ctrl, x, y):
        """把鼠标移动到 (x, y)。开启抖动时分段移动并加微小抖动，模拟真人轨迹。"""
        steps = 0
        if getattr(self, "jitter_enabled", False):
            steps = max(0, min(12, int(getattr(self, "jitter_move_steps", 0))))
        if steps <= 0:
            ctrl.position = (int(x), int(y))
            return
        try:
            sx, sy = ctrl.position
        except Exception:
            sx, sy = x, y
        for i in range(1, steps + 1):
            if not self.running:
                break
            t = i / float(steps)
            nx = sx + (x - sx) * t
            ny = sy + (y - sy) * t
            ctrl.position = (int(nx), int(ny))
            time.sleep(random.uniform(0.015, 0.045))
        ctrl.position = (int(x), int(y))

    def _human_mouse_action(self, action):
        """拟人化点击：按下到松开之间加一个随机短暂停顿。非点击类沿用原逻辑。"""
        if not getattr(self, "jitter_enabled", False):
            return self._perform_mouse_action(action)
        click_map = {
            "左键单击": mouse.Button.left, "左键双击": mouse.Button.left,
            "右键单击": mouse.Button.right, "右键双击": mouse.Button.right,
            "中键单击": mouse.Button.middle,
        }
        if action not in click_map:
            return self._perform_mouse_action(action)
        controller = self.app.player.mouse_controller
        btn = click_map[action]
        times = 2 if "双击" in action else 1
        base_ms = max(0, int(getattr(self, "jitter_press_ms", 30)))
        for n in range(times):
            controller.press(btn)
            if base_ms > 0:
                time.sleep(random.uniform(base_ms * 0.0005, base_ms * 0.0015))
            controller.release(btn)
            if n < times - 1:
                time.sleep(random.uniform(0.04, 0.10))

    def _perform_mouse_action(self, action):
        controller = self.app.player.mouse_controller
        actions = {
            "左键单击":   lambda: controller.click(mouse.Button.left, 1),
            "左键双击":   lambda: controller.click(mouse.Button.left, 2),
            "右键单击":   lambda: controller.click(mouse.Button.right, 1),
            "右键双击":   lambda: controller.click(mouse.Button.right, 2),
            "中键单击":   lambda: controller.click(mouse.Button.middle, 1),
            "左键按下":   lambda: controller.press(mouse.Button.left),
            "左键释放":   lambda: controller.release(mouse.Button.left),
            "右键按下":   lambda: controller.press(mouse.Button.right),
            "右键释放":   lambda: controller.release(mouse.Button.right),
            "仅移动鼠标": lambda: None,
        }
        actions.get(action, actions["左键单击"])()
    
    # ---------- 键盘操作 ----------
    def _describe_key_action(self, task):
        """生成用于日志的键盘操作描述。"""
        if task.get("action") == TEXT_ACTION:
            text = str(task.get("key_text", ""))
            preview = text if len(text) <= 20 else text[:20] + "…"
            suffix = " + 回车" if task.get("key_enter_after") else ""
            return f"输入文本“{preview}”{suffix}"
        return f"按键 [{task.get('key_combo', '')}]"
    
    def _perform_keyboard_action(self, task):
        """执行识别后的键盘操作：按键组合/序列，或文本输入。"""
        controller = self.app.player.keyboard_controller
        if task.get("action") == TEXT_ACTION:
            text = str(task.get("key_text", ""))
            if text and not self._type_text(text):
                return False
            if task.get("key_enter_after"):
                self._human_delay(0.08)
                try:
                    controller.press(Key.enter)
                    controller.release(Key.enter)
                except Exception as e:
                    self.app.log_message(f"回车键执行失败：{str(e)}")
                    return False
            return True
        
        combo = str(task.get("key_combo", "")).strip()
        steps = parse_key_sequence(combo)
        if not steps:
            self.app.log_message(f"键盘操作未配置有效按键：{combo or '（空）'}")
            return False
        for step_index, keys in enumerate(steps):
            pressed = []
            try:
                for key in keys:
                    controller.press(key)
                    pressed.append(key)
                for key in reversed(pressed):
                    controller.release(key)
            except Exception as e:
                # 出错时确保按键被释放，避免“卡键”
                for key in reversed(pressed):
                    try:
                        controller.release(key)
                    except Exception:
                        pass
                self.app.log_message(f"键盘按键执行失败（{combo}）：{str(e)}")
                return False
            if step_index < len(steps) - 1:
                self._human_delay(0.15)
        return True
    
    def _type_text(self, text):
        """
        输入文本：ASCII 用 pynput 逐字输入，中文等非 ASCII 用 Win32 SendInput。
        全程不读写系统剪贴板，避免把你复制好的文件/图片顶掉。
        """
        text = str(text or "")
        if not text:
            return True
        if all(ord(ch) < 128 for ch in text):
            try:
                self.app.player.keyboard_controller.type(text)
                return True
            except Exception as e:
                self.app.log_message(f"逐字输入失败，改用系统输入：{str(e)}")
        if send_unicode_text(text):
            return True
        self.app.log_message(
            "文本输入失败：系统拒绝了键盘输入（若目标程序以管理员身份运行，请同样以管理员权限启动本软件）")
        return False
    
    def _is_blocked_match(self, match, invalid_points):
        """判断匹配位置是否落在已确认“点击无效”的区域附近（模板同尺寸，位置接近即视为同一目标）。"""
        mx, my, mw, mh = match[0], match[1], match[2], match[3]
        for ix, iy, iw, ih in invalid_points:
            if abs(mx - ix) < max(mw, iw) and abs(my - iy) < max(mh, ih):
                return True
        return False

    def _find_on_screen(self, task):
        try:
            image_path = task["image_path"]
            threshold = float(task.get("threshold", 0.75))
            if not os.path.exists(image_path):
                self.app.log_message(f"截图文件不存在：{image_path}")
                return None
            template = imread_unicode(image_path, cv2.IMREAD_COLOR)
            if template is None:
                return None
            screenshot = ImageGrab.grab(all_screens=True)
            self._grab_recovered()   # 抓屏成功：清连续失败计数，补一条折叠提示
            screen = cv2.cvtColor(np.array(screenshot), cv2.COLOR_RGB2BGR)
            th, tw = template.shape[:2]
            sh, sw = screen.shape[:2]
            if th > sh or tw > sw:
                return None
            result = cv2.matchTemplate(screen, template, cv2.TM_CCOEFF_NORMED)
            _, max_val, _, max_loc = cv2.minMaxLoc(result)
            if max_val >= threshold:
                origin = getattr(screenshot, "offset", (0, 0)) if hasattr(screenshot, "offset") else (0, 0)
                return int(origin[0]) + max_loc[0], int(origin[1]) + max_loc[1], tw, th, max_val
            return None
        except Exception as e:
            self._handle_grab_error(f"截图识别异常：{str(e)}")
            return None

    def _grab_recovered(self):
        """抓屏成功：重置连续失败计数；若之前折叠过日志，补一条恢复提示。"""
        try:
            if self._grab_error_hidden > 0:
                self.app.log_message(f"截图已恢复（期间 {self._grab_error_hidden} 次抓屏失败已折叠显示）")
            self._grab_fail_streak = 0
            self._grab_error_hidden = 0
            self._grab_error_last_log = 0.0
        except Exception:
            pass

    def _handle_grab_error(self, detail):
        """抓屏异常：同类报错 10 秒内只显示一条并折叠其余；连续失败达上限则快速停止。"""
        try:
            now = time.time()
            self._grab_error_hidden += 1
            if now - self._grab_error_last_log >= 10.0:
                hidden = max(0, self._grab_error_hidden - 1)
                suffix = f"（另有 {hidden} 次相同异常已折叠）" if hidden > 0 else ""
                self.app.log_message(detail + suffix)
                self._grab_error_hidden = 0
                self._grab_error_last_log = now

            # 只对「抓屏失败」快速停止；其它异常（读图/模板问题）仍交给原有超时保护
            low = str(detail).lower()
            if "screen grab failed" not in low and "grab" not in low:
                return
            self._grab_fail_streak += 1
            if self._grab_fail_streak < self.grab_fail_limit:
                return
            reason = f"截图失败：连续 {self._grab_fail_streak} 次无法抓取屏幕，已自动停止当前任务。"
            advice = (reason + " 常见原因：屏幕锁定/息屏、全屏程序独占、远程会话断开，"
                      "或目标程序以管理员身份运行。请恢复桌面后重新运行。")
            self.stop_reason = reason
            self.running = False
            self.app.log_message(advice)
            self.app.after(0, lambda: self.app.update_screenshot_mode_status(reason))
        except Exception:
            pass

    def _all_image_paths(self, tasks):
        paths = []
        for task in tasks:
            if task.get("type", "normal") == "branch":
                paths.extend(b.get("image_path") for b in task.get("branches", []) if b.get("image_path"))
            elif task.get("image_path"):
                paths.append(task.get("image_path"))
        return paths
    
    def save_tasks(self):
        self.data_dir.mkdir(parents=True, exist_ok=True)

        def norm_tasks(tasks):
            out = []
            for item in tasks:
                item = dict(item)
                if item.get("image_path"):
                    item["image_path"] = self._portable_image_name(item["image_path"])
                if item.get("type") == "branch":
                    branches = []
                    for b in item.get("branches", []):
                        b = dict(b)
                        if b.get("image_path"):
                            b["image_path"] = self._portable_image_name(b["image_path"])
                        branches.append(b)
                    item["branches"] = branches
                out.append(item)
            return out

        groups = [dict(g, tasks=norm_tasks(g.get("tasks", []))) for g in self.groups]
        data = {"version": 2, "active_group": self.active_group_name, "groups": groups}
        with open(self.save_file, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, indent=2)
    
    def load_tasks(self):
        try:
            if not self.save_file.exists():
                self.groups = [{"name": "默认组", "tasks": []}]
                return
            data = json.loads(self.save_file.read_text(encoding="utf-8"))
            if isinstance(data, list):
                # 自动迁移旧版单列表格式。
                for item in data:
                    if isinstance(item, dict):
                        item.setdefault("type", "normal")
                self.groups = [{"name": "默认组", "tasks": data}]
                self.active_group_name = "默认组"
                self.save_tasks()
            elif isinstance(data, dict) and isinstance(data.get("groups"), list):
                self.groups = data.get("groups") or [{"name": "默认组", "tasks": []}]
                self.active_group_name = data.get("active_group") or self.groups[0].get("name", "默认组")
            else:
                self.groups = [{"name": "默认组", "tasks": []}]
            for group in self.groups:
                group.setdefault("name", "未命名组")
                group.setdefault("tasks", [])
                # 每个截图组自己的整组循环次数（老数据没有则默认 1 次）
                try:
                    group["loop_times"] = max(1, min(9999, int(group.get("loop_times", 1) or 1)))
                except Exception:
                    group["loop_times"] = 1
                for item in group["tasks"]:
                    item.setdefault("type", "normal")
                    if item.get("type") == "normal":
                        item.setdefault("anchor_x", None);
                        item.setdefault("anchor_y", None)
                        item.setdefault("offset_x", 0);
                        item.setdefault("offset_y", 0)
                        item.setdefault("threshold", 0.75);
                        item.setdefault("action", "左键单击")
                        item.setdefault("wait_seconds", 0.0);
                        item.setdefault("repeat_count", 1)
                        item.setdefault("key_combo", "")
                        item.setdefault("key_text", "")
                        item.setdefault("key_enter_after", False)
                        item.setdefault("scroll_notches", 5)
                        item.setdefault("stop_after_hits", 0)
                        item.setdefault("adaptive_scroll", False)
                        item.setdefault("verify_click", False)
                    elif item.get("type") == "branch":
                        item.setdefault("repeat_until_miss", False)
                        item.setdefault("verify_click", False)
                        for branch in item.get("branches", []):
                            branch.setdefault("action", "左键单击")
                            branch.setdefault("key_combo", "")
                            branch.setdefault("key_text", "")
                            branch.setdefault("key_enter_after", False)
                            branch.setdefault("scroll_notches", 5)
                            branch.setdefault("stop_after_hits", 0)
                            branch.setdefault("verify_click", False)
                # 截图路径自适应：兼容相对文件名，以及换了电脑后失效的旧绝对路径——
                # 按文件名在当前数据目录 / 软件文件夹里找同名文件，找到就改写为可用路径
                for group in self.groups:
                    for item in group["tasks"]:
                        if item.get("image_path"):
                            item["image_path"] = self._resolve_image_path(item["image_path"])
                        if item.get("type") == "branch":
                            for branch in item.get("branches", []):
                                if branch.get("image_path"):
                                    branch["image_path"] = self._resolve_image_path(branch["image_path"])
        except Exception as e:
            self.groups = [{"name": "默认组", "tasks": []}]
            self.active_group_name = "默认组"
            self.app.log_message(f"加载截图流程失败：{str(e)}")

    def _portable_base(self):
        """软件文件夹：打包后为 exe 所在目录，开发运行为脚本所在目录。"""
        try:
            if getattr(sys, "frozen", False):
                return Path(sys.executable).resolve().parent
            return Path(__file__).resolve().parent
        except Exception:
            return self.data_dir.parent

    def _resolve_image_path(self, path_str):
        """把任务里存的截图路径解析为实际存在的文件：
        ① 路径有效 → 原样使用；② 失效的绝对路径/相对文件名 → 按文件名依次在
        screenshot_click\\images、软件文件夹根目录找同名文件；③ 都没有 → 原样返回（由调用方报不存在）。"""
        if not path_str:
            return path_str
        try:
            p = Path(path_str)
            if p.exists():
                return str(p)
            for cand in (self.image_dir / p.name, self._portable_base() / p.name):
                if cand.exists():
                    return str(cand)
        except Exception:
            pass
        return path_str

    def _portable_image_name(self, path_str):
        """保存时把数据目录内的截图路径写成相对文件名（整个文件夹拷走后仍可用）。"""
        try:
            p = Path(path_str)
            if p.exists() and self.image_dir in p.parents:
                return p.name
        except Exception:
            pass
        return path_str
    
    def _delete_unused_image(self, image_path):
        if not image_path:
            return
        all_tasks = []
        for group in self.groups:
            all_tasks.extend(group.get("tasks", []))
        if image_path in self._all_image_paths(all_tasks):
            return
        try:
            path = Path(image_path)
            if path.exists() and path.parent == self.image_dir:
                path.unlink()
        except Exception:
            pass


class ScriptManager:
    def __init__(self, save_dir="scripts", img_dir="images"):
        self.save_dir = save_dir
        self.img_dir = img_dir
        os.makedirs(save_dir, exist_ok=True)
        os.makedirs(img_dir, exist_ok=True)
    
    def save_script(self, name, events):
        try:
            path = os.path.join(self.save_dir, f"{name}.json")
            with open(path, 'w') as f:
                json.dump(events, f, indent=2)
        except Exception as e:
            messagebox.showerror("保存失败", f"错误信息：{str(e)}")
    
    def load_script(self, name):
        path = os.path.join(self.save_dir, f"{name}.json")
        with open(path, 'r') as f:
            return json.load(f)
    
    def list_scripts(self):
        return [f[:-5] for f in os.listdir(self.save_dir) if f.endswith('.json')]
    
    def delete_script(self, name):
        path = os.path.join(self.save_dir, f"{name}.json")
        if os.path.exists(path):
            os.remove(path)
        
        # 同时删除关联的图片
        img_path = os.path.join(self.img_dir, f"{name}.png")
        if os.path.exists(img_path):
            os.remove(img_path)
    
    def save_image(self, script_name, image):
        """保存脚本关联的图像"""
        path = os.path.join(self.img_dir, f"{script_name}.png")
        image.save(path)
        return path
    
    def get_image_path(self, script_name):
        """获取脚本关联的图像路径"""
        path = os.path.join(self.img_dir, f"{script_name}.png")
        return path if os.path.exists(path) else None


class ScriptGroupManager:
    def __init__(self, save_dir="script_groups"):
        self.save_dir = save_dir
        os.makedirs(save_dir, exist_ok=True)
    
    def save_group(self, name, scripts, notice=""):
        # scripts 可以是字符串列表或字典列表，统一转为字典格式
        script_items = []
        for item in scripts:
            if isinstance(item, dict):
                script_items.append(item)
            else:
                script_items.append({"name": item, "notice": ""})
        data = {
            "name":    name,
            "scripts": script_items,
            "notice":  notice
        }
        path = os.path.join(self.save_dir, f"{name}.json")
        with open(path, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, indent=2)
    
    def load_group(self, name):
        path = os.path.join(self.save_dir, f"{name}.json")
        with open(path, "r", encoding="utf-8") as f:
            data = json.load(f)
        # 兼容旧版本：为每个步骤添加默认的 wait_seconds 和 auto_continue
        if "steps" in data:
            for step in data["steps"]:
                step.setdefault("wait_seconds", 0.0)
                step.setdefault("auto_continue", True)
        return data
    
    def list_groups(self):
        return [f[:-5] for f in os.listdir(self.save_dir) if f.endswith(".json")]
    
    def delete_group(self, name):
        path = os.path.join(self.save_dir, f"{name}.json")
        if os.path.exists(path):
            os.remove(path)


class MixedGroupManager:
    """混合组管理器：支持混合脚本、脚本组、截图组、截图任务"""
    
    def __init__(self, save_dir="mixed_groups"):
        self.save_dir = save_dir
        os.makedirs(save_dir, exist_ok=True)
    
    def save_group(self, name, steps, notice=""):
        """steps: 列表，每个元素为 dict，必须包含 'type' 和必要的参数"""
        data = {
            "name":   name,
            "steps":  steps,
            "notice": notice
        }
        path = os.path.join(self.save_dir, f"{name}.json")
        with open(path, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, indent=2)
    
    def load_group(self, name):
        path = os.path.join(self.save_dir, f"{name}.json")
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f)
    
    def list_groups(self):
        return [f[:-5] for f in os.listdir(self.save_dir) if f.endswith(".json")]
    
    def delete_group(self, name):
        path = os.path.join(self.save_dir, f"{name}.json")
        if os.path.exists(path):
            os.remove(path)


# ---------- 定时任务模块 ----------


class CountdownOverlay(tk.Toplevel):
    """
    定时任务启动前的倒计时提示窗：
    - 置顶显示在屏幕中下方，不抢键盘焦点，用户可以先停下手中的输入；
    - 倒计时结束自动执行，也可点“立即开始”或“取消本次”。
    """

    def __init__(self, master, seconds, headline, detail, on_finish):
        super().__init__(master)
        self.duration = max(0.1, float(seconds))
        self._on_finish = on_finish
        self._finished = False
        self._start_time = time.time()
        self._last_second = None

        try:
            self.overrideredirect(True)
            self.attributes("-topmost", True)
        except Exception:
            pass

        width, height = 470, 225
        try:
            screen_w = self.winfo_screenwidth()
            screen_h = self.winfo_screenheight()
            x = int((screen_w - width) / 2)
            y = int(screen_h * 0.60)
            self.geometry(f"{width}x{height}+{x}+{y}")
        except Exception:
            self.geometry(f"{width}x{height}")

        bg = "#0f2436"
        card = tk.Frame(self, bg=bg, highlightthickness=2, highlightbackground="#37c2ff")
        card.pack(fill=tk.BOTH, expand=True)

        tk.Label(card, text=headline, font=("微软雅黑", 13, "bold"),
                 fg="#e9f6ff", bg=bg).pack(pady=(14, 2))
        tk.Label(card, text=detail, font=("微软雅黑", 9), fg="#9fd0e8", bg=bg,
                 wraplength=430, justify=tk.CENTER).pack(pady=(0, 2))

        self.number_label = tk.Label(card, text=str(int(round(self.duration))),
                                     font=("微软雅黑", 32, "bold"), fg="#37c2ff", bg=bg)
        self.number_label.pack()

        self.progress = ttk.Progressbar(card, orient=tk.HORIZONTAL, length=390,
                                        mode="determinate", maximum=100)
        self.progress.pack(pady=(4, 8))

        btn_row = tk.Frame(card, bg=bg)
        btn_row.pack(pady=(0, 12))
        tk.Button(btn_row, text="立即开始", command=lambda: self._finish(True),
                  bg="#1d7fbf", fg="white", activebackground="#2b95d8", activeforeground="white",
                  relief=tk.FLAT, font=("微软雅黑", 9), width=14).pack(side=tk.LEFT, padx=6)
        tk.Button(btn_row, text="取消本次", command=lambda: self._finish(False),
                  bg="#4a5a66", fg="white", activebackground="#5c6e7b", activeforeground="white",
                  relief=tk.FLAT, font=("微软雅黑", 9), width=14).pack(side=tk.LEFT, padx=6)

        try:
            self.lift()
            self.attributes("-topmost", True)
        except Exception:
            pass

        self._beep(1200, 90)
        self.after(30, self._tick)

    @staticmethod
    def _beep(freq, duration):
        try:
            import winsound
            winsound.Beep(int(freq), int(duration))
        except Exception:
            pass

    def _tick(self):
        if self._finished:
            return
        elapsed = time.time() - self._start_time
        remaining = max(0.0, self.duration - elapsed)
        try:
            self.progress["value"] = min(100.0, elapsed / self.duration * 100.0)
        except Exception:
            pass
        sec_display = int(remaining + 0.999)
        if sec_display != self._last_second:
            self._last_second = sec_display
            try:
                self.number_label.config(text=str(max(1, sec_display)))
            except Exception:
                pass
            if 0 < sec_display <= 3:
                self._beep(880, 60)
        if remaining <= 0:
            self._finish(True)
            return
        self.after(50, self._tick)

    def _finish(self, proceed):
        if self._finished:
            return
        self._finished = True
        try:
            self.destroy()
        except Exception:
            pass
        if callable(self._on_finish):
            try:
                self._on_finish(bool(proceed))
            except Exception:
                pass


def ask_scheduler_countdown(app, seconds, headline, detail):
    """
    在工作线程中调用：主线程弹出倒计时窗，并阻塞等待结果。
    返回 True 表示继续执行，False 表示用户取消本次。
    """
    if seconds is None or float(seconds) <= 0:
        return True
    result = {"proceed": True}
    done = Event()

    def _on_finish(proceed):
        result["proceed"] = proceed
        done.set()

    def _show():
        try:
            CountdownOverlay(app, seconds, headline, detail, _on_finish)
        except Exception as e:
            try:
                app.log_message(f"倒计时提示窗创建失败：{str(e)}")
            except Exception:
                pass
            _on_finish(True)

    try:
        app.after(0, _show)
    except Exception:
        return True
    done.wait(timeout=float(seconds) + 120)
    return bool(result["proceed"])


class ScheduledTask:
    """单个定时任务的数据结构；兼容旧版仅保存 script_name 的配置。"""
    
    TYPE_LABELS = {
        "script":           "普通脚本",
        "script_group":     "脚本组",
        "screenshot_group": "截图流程组",
        "mixed_group":      "混合组",  # 新增
    }
    
    def __init__(self, task_id, target_name=None, rule_type="daily", hour=0, minute=0,
                 weekdays=None, month_day=None, year_month_day=None,
                 repeat_count=0, enabled=True, task_type="script", script_name=None,
                 countdown=-1):
        self.id = task_id
        # 兼容旧调用：ScheduledTask(..., script_name=xxx)
        self.task_type = task_type or "script"
        self.target_name = target_name if target_name is not None else script_name
        self.target_name = self.target_name or ""
        self.rule_type = rule_type
        self.hour = int(hour)
        self.minute = int(minute)
        self.weekdays = weekdays or []
        self.month_day = month_day
        self.year_month_day = year_month_day
        self.repeat_count = repeat_count
        self.enabled = enabled
        # -1 表示跟随全局默认倒计时；0 表示不提示直接执行；>0 为本次倒计时秒数
        self.countdown = -1 if countdown is None else int(countdown)
        self.next_run_time = None

    def resolve_countdown(self, app):
        """返回本任务实际使用的倒计时秒数。"""
        if self.countdown is not None and self.countdown >= 0:
            return float(self.countdown)
        default = getattr(app, "scheduler_countdown", DEFAULT_SCHEDULER_COUNTDOWN)
        try:
            return max(0.0, float(default))
        except Exception:
            return float(DEFAULT_SCHEDULER_COUNTDOWN)
    
    @property
    def script_name(self):
        """旧版代码兼容别名。"""
        return self.target_name
    
    @script_name.setter
    def script_name(self, value):
        self.target_name = value or ""
    
    @property
    def type_text(self):
        return self.TYPE_LABELS.get(self.task_type, self.task_type)
    
    def to_dict(self):
        return {
            "id":             self.id,
            "task_type":      self.task_type,
            "target_name":    self.target_name,
            # 同时保留旧字段，便于旧版本回退读取。
            "script_name":    self.target_name if self.task_type == "script" else None,
            "rule_type":      self.rule_type,
            "hour":           self.hour,
            "minute":         self.minute,
            "weekdays":       self.weekdays,
            "month_day":      self.month_day,
            "year_month_day": self.year_month_day,
            "repeat_count":   self.repeat_count,
            "enabled":        self.enabled,
            "countdown":      self.countdown,
        }
    
    @classmethod
    def from_dict(cls, data):
        # 老配置没有 task_type/target_name 时，自动迁移为普通脚本。
        task_type = data.get("task_type", "script")
        target_name = data.get("target_name") or data.get("script_name", "")
        return cls(
            task_id=data.get("id", -1),
            target_name=target_name,
            task_type=task_type,
            rule_type=data.get("rule_type", "daily"),
            hour=data.get("hour", 0),
            minute=data.get("minute", 0),
            weekdays=data.get("weekdays", []),
            month_day=data.get("month_day"),
            year_month_day=data.get("year_month_day"),
            repeat_count=data.get("repeat_count", 0),
            enabled=data.get("enabled", True),
            countdown=data.get("countdown", -1),
        )


class TaskScheduler:
    """定时任务调度器（单例）"""

    BUSY_RETRY_SECONDS = 30          # 被占用时每 30 秒重新检查一次
    BUSY_FORCE_SECONDS = 30 * 60    # 占用过久：强制释放卡死状态，保证定时任务能执行

    def __init__(self, app):
        self.app = app
        self.tasks = []
        self.running = False
        self.thread = None
        self.lock = Lock()
        self.task_counter = 0
        
        # 确定用户配置目录
        if sys.platform == "win32":
            appdata = os.environ.get("APPDATA", os.path.expanduser("~"))
            config_dir = Path(appdata) / "MiaoXiangQiJi"
        else:
            config_dir = Path.home() / ".config" / "miaoxiang_qiji"
        
        # 创建目录（如果不存在）
        config_dir.mkdir(parents=True, exist_ok=True)
        
        self.save_file = config_dir / "scheduled_tasks.json"

        # 触发去重（v1.1.5）：同一次触发（任务ID + 日期 + 时分）只允许执行一次。
        # 用磁盘标记做跨进程锁 —— 软件被打开两个实例时，两个调度器同时到点，
        # 只有一个能抢到标记，另一个直接跳过，避免同一定时任务被跑两遍。
        self.slot_dir = config_dir / "scheduler_slots"
        self._fired_slots = set()
        # 定时任务被正在运行的自动化任务挡住时改为「延后补跑」：
        # 记录首次延后时间与日志限频时间，避免每 30 秒刷屏
        self._deferred_since = {}
        self._defer_last_log = {}
        try:
            self.slot_dir.mkdir(parents=True, exist_ok=True)
            self._cleanup_slot_markers()
        except Exception:
            pass

        # 可选：打印日志确认路径
        self.app.log_message(f"定时任务文件路径: {self.save_file}")
        if _detect_other_instance():
            self.app.log_message(
                "⚠️ 检测到另一个喵想奇记实例正在运行：定时任务已启用跨实例去重，"
                "但建议只保留一个窗口（重复打开会导致界面/手动任务也跑两份）")
    
    def start(self):
        if self.running:
            return
        self.running = True
        self.load_tasks()
        self.thread = threading.Thread(target=self._schedule_loop, daemon=True)
        self.thread.start()
        self.app.log_message("定时任务调度器已启动")
    
    def stop(self):
        self.running = False
        if self.thread and self.thread.is_alive():
            self.thread.join(timeout=1.0)
    
    def add_task(self, task):
        with self.lock:
            task.id = self.task_counter
            self.task_counter += 1
            self.tasks.append(task)
            self._update_next_run_time(task)
        # 异步保存，避免阻塞UI
        threading.Thread(target=self.save_tasks, daemon=True).start()
        self.app.log_message(f"添加定时任务: {task.type_text} [{task.target_name}] ({task.rule_type})")
    
    def remove_task(self, task_id):
        with self.lock:
            for i, t in enumerate(self.tasks):
                if t.id == task_id:
                    del self.tasks[i]
                    threading.Thread(target=self.save_tasks, daemon=True).start()
                    self.app.log_message(f"删除定时任务 ID={task_id}")
                    return True
        return False
    
    def get_tasks(self):
        with self.lock:
            return self.tasks.copy()
    
    def _slot_key(self, task):
        """一次触发的唯一标识：任务ID + 当天日期 + 计划时分。"""
        now = datetime.now()
        return (f"{getattr(task, 'id', -1)}_"
                f"{now.strftime('%Y%m%d')}_"
                f"{int(task.hour):02d}{int(task.minute):02d}")

    def _cleanup_slot_markers(self):
        """清掉 2 天前的去重标记，避免目录无限增长。"""
        try:
            cutoff = time.time() - 2 * 86400
            for p in self.slot_dir.glob("*.fired"):
                try:
                    if p.stat().st_mtime < cutoff:
                        p.unlink()
                except Exception:
                    pass
        except Exception:
            pass

    def _automation_busy(self):
        """当前是否有自动化任务在跑；顺带复位「线程已退出但标志没清」的僵死状态。"""
        app = self.app
        try:
            engine = app.screenshot_engine
            worker = getattr(engine, "thread", None)
            if engine.running and not (worker and worker.is_alive()):
                engine.running = False
                app.log_message("⚠️ 截图流程运行标志异常（工作线程已退出），已自动复位，避免挡住定时任务")
        except Exception:
            pass
        try:
            player = app.player
            worker = getattr(player, "_thread", None)
            if player.is_playing and not (worker and worker.is_alive()):
                player.is_playing = False
                app.log_message("⚠️ 脚本播放状态异常（工作线程已退出），已自动复位，避免挡住定时任务")
        except Exception:
            pass
        try:
            return bool(app.player.is_playing or app.screenshot_engine.running)
        except Exception:
            return False

    def _release_slot(self, task):
        """本次触发尚未真正执行，释放去重名额，保证延后补跑时还能抢到名额。"""
        try:
            key = self._slot_key(task)
            self._fired_slots.discard(key)
            try:
                (self.slot_dir / f"{key}.fired").unlink()
            except FileNotFoundError:
                pass
        except Exception:
            pass

    def _defer_due_task(self, task, type_text="定时任务", target=""):
        """有任务在跑时：只把触发时间推迟 30 秒，不消耗执行次数、不推进到下一周期。
        空闲后自动补跑；长时间被占用则强制释放僵死状态，保证定时任务最终能执行。"""
        now = datetime.now()
        first = self._deferred_since.setdefault(task.id, now)
        waited = (now - first).total_seconds()
        label = f"定时任务 [{type_text}：{target}]"
        if waited >= self.BUSY_FORCE_SECONDS:
            self.app.log_message(
                f"⚠️ {label} 已被正在运行的自动化任务挡住超过 "
                f"{self.BUSY_FORCE_SECONDS // 60:g} 分钟，强制停止当前任务以保证定时任务执行")
            try:
                self.app.screenshot_engine.stop(log=False)
            except Exception:
                pass
            try:
                self.app.player.stop()
            except Exception:
                pass
            self._deferred_since.pop(task.id, None)
            self._defer_last_log.pop(task.id, None)
        else:
            last = self._defer_last_log.get(task.id)
            if last is None or (now - last).total_seconds() >= 300:
                self.app.log_message(
                    f"⏳ {label} 已延后：当前有自动化任务在运行，结束后自动补跑"
                    "（每 30 秒检查一次，不会跳过本次）")
                self._defer_last_log[task.id] = now
        with self.lock:
            task.next_run_time = now + timedelta(seconds=self.BUSY_RETRY_SECONDS)

    def _claim_slot(self, task):
        """抢占本次触发名额；True=可以执行，False=这一次已被执行过。

        双重保护：
        - 内存集合挡同一进程内重复调度；
        - 磁盘标记用 O_EXCL 原子创建，挡住另一个实例同时触发同一任务。
        磁盘不可写时退化为仅内存去重，绝不阻断正常任务。
        """
        try:
            key = self._slot_key(task)
        except Exception:
            return True
        if key in self._fired_slots:
            return False
        path = self.slot_dir / f"{key}.fired"
        try:
            fd = os.open(str(path), os.O_CREAT | os.O_EXCL | os.O_WRONLY)
            try:
                os.write(fd, datetime.now().strftime("%Y-%m-%d %H:%M:%S")
                         .encode("utf-8"))
            finally:
                os.close(fd)
        except FileExistsError:
            return False
        except Exception:
            pass
        self._fired_slots.add(key)
        return True

    def _update_next_run_time(self, task):
        """计算任务的下次执行时间"""
        now = datetime.now()
        base = now.replace(hour=task.hour, minute=task.minute, second=0, microsecond=0)
        if task.rule_type == 'once':
            if base > now:
                task.next_run_time = base
            else:
                task.next_run_time = None
        elif task.rule_type == 'daily':
            if base > now:
                task.next_run_time = base
            else:
                task.next_run_time = base + timedelta(days=1)
        elif task.rule_type == 'weekly':
            target_weekday = task.weekdays
            if not target_weekday:
                target_weekday = [now.weekday()]
            found = None
            for days_ahead in range(1, 8):
                check_date = now + timedelta(days=days_ahead)
                if check_date.weekday() in target_weekday:
                    found = check_date.replace(hour=task.hour, minute=task.minute, second=0, microsecond=0)
                    break
            task.next_run_time = found
        elif task.rule_type == 'monthly':
            target_day = task.month_day if task.month_day else now.day
            year = now.year
            month = now.month
            try:
                candidate = datetime(year, month, target_day, task.hour, task.minute)
            except ValueError:
                candidate = None
            if candidate and candidate > now:
                task.next_run_time = candidate
            else:
                if month == 12:
                    year += 1
                    month = 1
                else:
                    month += 1
                try:
                    candidate = datetime(year, month, target_day, task.hour, task.minute)
                except ValueError:
                    candidate = None
                task.next_run_time = candidate
        elif task.rule_type == 'yearly':
            month, day = task.year_month_day if task.year_month_day else (now.month, now.day)
            year = now.year
            try:
                candidate = datetime(year, month, day, task.hour, task.minute)
            except ValueError:
                candidate = None
            if candidate and candidate > now:
                task.next_run_time = candidate
            else:
                try:
                    candidate = datetime(year + 1, month, day, task.hour, task.minute)
                except ValueError:
                    candidate = None
                task.next_run_time = candidate
        else:
            task.next_run_time = None
    
    def _schedule_loop(self):
        while self.running:
            now = datetime.now()
            tasks_to_execute = []
            with self.lock:
                for task in self.tasks:
                    if not task.enabled:
                        continue
                    if task.next_run_time and task.next_run_time <= now:
                        tasks_to_execute.append(task)
            for task in tasks_to_execute:
                type_text = getattr(task, "type_text", "定时任务")
                target = (getattr(task, "target_name", None)
                          or getattr(task, "script_name", ""))
                # 有自动化任务在跑：延后补跑，绝不直接跳过。
                # 老逻辑在这里直接 return True，调度器会把本次触发推到下一个周期（明天），
                # 于是截图任务卡住几分钟就把后面的定时任务全吃掉了。
                if self._automation_busy():
                    self._defer_due_task(task, type_text, target)
                    continue
                self._deferred_since.pop(task.id, None)
                self._defer_last_log.pop(task.id, None)
                # 同一次触发只执行一次：挡住双实例 / 重复调度导致的重复执行
                if not self._claim_slot(task):
                    self.app.log_message(
                        f"定时任务重复触发已忽略（该时刻已执行过）："
                        f"{task.type_text} [{task.target_name}]")
                    with self.lock:
                        try:
                            self._update_next_run_time(task)
                            if (task.next_run_time is not None
                                    and task.next_run_time <= datetime.now()):
                                # 兜底：万一下次时间没推进，直接推迟 1 分钟，避免日志刷屏
                                task.next_run_time = datetime.now() + timedelta(minutes=1)
                        except Exception:
                            task.next_run_time = datetime.now() + timedelta(minutes=1)
                    threading.Thread(target=self.save_tasks, daemon=True).start()
                    continue
                # 执行任务；返回 False 表示用户在倒计时期间取消了本次
                started = self._execute_task(task)
                if started == "busy":
                    # 倒计时期间用户又启动了任务：释放名额并延后，不消耗本次触发
                    self._release_slot(task)
                    self._defer_due_task(task, type_text, target)
                    continue
                with self.lock:
                    if not started:
                        self.app.log_message(
                            f"定时任务本次已取消：{task.type_text} [{task.target_name}]")
                        if task.rule_type == 'once':
                            # 单次任务取消后不再重复触发，保留记录但置为禁用
                            task.enabled = False
                            task.next_run_time = None
                        else:
                            self._update_next_run_time(task)
                        threading.Thread(target=self.save_tasks, daemon=True).start()
                        continue
                    # 处理有限重复次数（次数 > 0）
                    if task.repeat_count > 0:
                        task.repeat_count -= 1
                        if task.repeat_count == 0:
                            # 次数用尽，删除任务
                            self.tasks.remove(task)
                            threading.Thread(target=self.save_tasks, daemon=True).start()
                            continue
                    # 更新下次执行时间（无限次或还有剩余次数）
                    self._update_next_run_time(task)
                    # 如果是单次任务且更新后没有下次时间，删除
                    if task.rule_type == 'once' and task.next_run_time is None:
                        self.tasks.remove(task)
                        threading.Thread(target=self.save_tasks, daemon=True).start()
                    else:
                        # 其他情况（包括无限每日任务）保存任务状态
                        threading.Thread(target=self.save_tasks, daemon=True).start()
            time.sleep(1)
    
    def _execute_task(self, task):
        """根据任务类型执行普通脚本、脚本组或截图流程组。

        返回 False 表示用户在启动倒计时中取消了本次执行（不计入执行次数）。
        """
        task_type = getattr(task, "task_type", "script")
        target = getattr(task, "target_name", None) or getattr(task, "script_name", "")
        type_text = getattr(task, "type_text", task_type)
        
        # 有任务在跑时不打扰用户，也不弹倒计时（返回 "busy" 让调度器延后补跑）
        try:
            busy = self._automation_busy()
        except Exception:
            busy = False
        if busy:
            self.app.log_message(
                f"定时任务 [{type_text}：{target}] 延后：当前已有自动化任务在执行")
            return "busy"
        
        # 启动倒计时：给用户时间先放下手中的输入
        seconds = task.resolve_countdown(self.app)
        if seconds > 0:
            self.app.log_message(
                f"定时任务即将执行（{seconds:g} 秒倒计时）：{type_text} [{target}]")
            if not ask_scheduler_countdown(
                    self.app, seconds,
                    headline="定时任务即将自动执行",
                    detail=f"{type_text}：{target}\n倒计时结束后开始，可点“取消本次”跳过"):
                return False
        
        def run():
            try:
                try:
                    self.app._signal_task_activity()
                except Exception:
                    pass
                self.app.log_message(f"定时任务触发：{type_text} [{target}]")
                
                if task_type == "script":
                    events = self.app.script_manager.load_script(target)
                    if not events:
                        self.app.log_message(f"定时任务失败：找不到或脚本为空 [{target}]")
                        return
                    self.app.player.current_script = target
                    speed = max(1, int(self.app.speed_var.get())) if hasattr(self.app, "speed_var") else 1
                    self.app.player.play_events(events, speed=speed, repeat=1)
                    self.app.log_message(f"定时普通脚本完成：[{target}]")
                
                elif task_type == "script_group":
                    if target not in self.app.script_group_manager.list_groups():
                        self.app.log_message(f"定时任务失败：找不到脚本组 [{target}]")
                        return
                    group = self.app.script_group_manager.load_group(target)
                    scripts = group.get("scripts", [])
                    if not scripts:
                        self.app.log_message(f"定时任务失败：脚本组为空 [{target}]")
                        return
                    speed = max(1, int(self.app.speed_var.get())) if hasattr(self.app, "speed_var") else 1
                    for index, item in enumerate(scripts, 1):
                        if self.app.player.should_stop:
                            break
                        script_name = item.get("name") if isinstance(item, dict) else str(item)
                        events = self.app.script_manager.load_script(script_name)
                        if not events:
                            self.app.log_message(
                                f"脚本组 [{target}] 跳过不存在或为空的脚本：{script_name}")
                            continue
                        self.app.log_message(
                            f"定时脚本组 [{target}]：执行 {index}/{len(scripts)} [{script_name}]")
                        self.app.player.current_script = script_name
                        self.app.player.play_events(events, speed=speed, repeat=1)
                    self.app.log_message(f"定时脚本组完成：[{target}]")
                
                elif task_type == "screenshot_group":
                    engine = self.app.screenshot_engine
                    if target not in engine.list_groups():
                        self.app.log_message(f"定时任务失败：找不到截图流程组 [{target}]")
                        return
                    if not engine.set_active_group(target):
                        self.app.log_message(f"定时任务失败：无法切换截图流程组 [{target}]")
                        return
                    if not engine.tasks:
                        self.app.log_message(f"定时任务失败：截图流程组为空 [{target}]")
                        return
                    engine.start()
                    self.app.log_message(f"定时截图流程组已启动：[{target}]")
                
                elif task_type == "mixed_group":
                    mgr = self.app.mixed_group_manager
                    if target not in mgr.list_groups():
                        self.app.log_message(f"定时任务失败：找不到混合组 [{target}]")
                        return
                    group = mgr.load_group(target)
                    steps = group.get("steps", [])
                    if not steps:
                        self.app.log_message(f"定时任务失败：混合组为空 [{target}]")
                        return
                    
                    def run_mixed():
                        # 执行混合组步骤，忽略 auto_continue，全部自动继续
                        for idx, step in enumerate(steps, 1):
                            if self.app.player.should_stop:
                                break
                            success, _ = self.app._execute_mixed_step(step, target, idx, len(steps))
                            if not success:
                                self.app.log_message(f"定时混合组步骤 {idx} 执行失败，终止")
                                break
                        self.app.log_message(f"定时混合组完成：[{target}]")
                    
                    threading.Thread(target=run_mixed, daemon=True).start()
                    self.app.log_message(f"定时混合组已启动：[{target}]")
                
                else:
                    self.app.log_message(f"定时任务失败：未知任务类型 [{task_type}]")
            
            except Exception as e:
                self.app.log_message(f"定时任务执行出错 [{type_text}：{target}]：{str(e)}")
        
        threading.Thread(target=run, daemon=True).start()
        return True
    
    def save_tasks_sync(self):
        """同步保存任务到文件（用于退出时）"""
        try:
            data = []
            with self.lock:
                for task in self.tasks:
                    data.append(task.to_dict())
            with open(self.save_file, 'w', encoding='utf-8') as f:
                json.dump(data, f, indent=2, ensure_ascii=False)
            self.app.log_message(f"定时任务已保存到 {self.save_file}")
        except Exception as e:
            self.app.log_message(f"保存定时任务失败: {str(e)}")
    
    def save_tasks(self):
        """异步保存（供运行时使用）"""
        threading.Thread(target=self.save_tasks_sync, daemon=True).start()
    
    def load_tasks(self):
        try:
            if not os.path.exists(self.save_file):
                self.app.log_message("没有找到定时任务文件，将创建新文件")
                return
            with open(self.save_file, 'r', encoding='utf-8') as f:
                data = json.load(f)
            tasks = []
            max_id = 0
            for item in data:
                task = ScheduledTask.from_dict(item)
                tasks.append(task)
                if task.id > max_id:
                    max_id = task.id
            with self.lock:
                self.tasks = tasks
                self.task_counter = max_id + 1
            for task in self.tasks:
                self._update_next_run_time(task)
            self.app.log_message(f"成功加载 {len(self.tasks)} 个定时任务")
        except Exception as e:
            self.app.log_message(f"加载定时任务失败: {str(e)}")
            # 可选择使用 messagebox 警告用户
            # messagebox.showwarning("警告", f"定时任务加载失败，数据可能已损坏: {str(e)}")


class TaskManagementDialog(tk.Toplevel):
    def __init__(self, parent, scheduler):
        super().__init__(parent)
        self.parent = parent
        self.scheduler = scheduler
        self.title("定时任务管理")
        self.geometry("780x560")
        _center_window(self, self.parent)
        self.minsize(620, 460)
        self._set_window_icon(self)  # 为自己设置图标
        self.setup_ui()
        self.refresh_task_list()
    
    def _set_window_icon(self, window):
        """为指定的窗口设置图标"""
        try:
            if hasattr(self.parent, 'icon_path') and self.parent.icon_path:
                window.iconbitmap(self.parent.icon_path)
        except:
            pass
    
    def _auto_ui_scale(self, event=None):
        """统一UI防溢出保护：窗口缩放时保持控件可见。"""
        try:
            w = self.winfo_width()
            h = self.winfo_height()
            if w < 900 or h < 600:
                return
        except:
            pass
    
    def setup_ui(self):
        # 启动倒计时默认值（全局）
        setting_bar = ttk.LabelFrame(self, text="启动提示", padding=8)
        setting_bar.pack(fill=tk.X, padx=10, pady=(8, 0))
        ttk.Label(setting_bar, text="定时任务触发前倒计时：").pack(side=tk.LEFT)
        self.countdown_var = tk.IntVar(
            value=int(getattr(self.parent, "scheduler_countdown", DEFAULT_SCHEDULER_COUNTDOWN)))
        ttk.Spinbox(setting_bar, from_=0, to=60, textvariable=self.countdown_var,
                    width=5).pack(side=tk.LEFT, padx=5)
        ttk.Label(setting_bar, text="秒（0 = 不提示直接执行；倒计时期间可取消本次）").pack(side=tk.LEFT)
        ttk.Button(setting_bar, text="保存默认值",
                   command=self.save_default_countdown).pack(side=tk.LEFT, padx=10)
        
        list_frame = ttk.LabelFrame(self, text="当前定时任务", padding=10)
        list_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=5)
        
        columns = ('ID', '类型', '目标', '规则', '时间', '剩余次数', '倒计时', '状态')
        self.tree = ttk.Treeview(list_frame, columns=columns, show='headings', height=12)
        for col in columns:
            self.tree.heading(col, text=col)
            self.tree.column(col, width=100)
        self.tree.column('类型', width=95)
        self.tree.column('目标', width=175)
        self.tree.column('规则', width=70)
        self.tree.column('时间', width=70)
        self.tree.column('剩余次数', width=75)
        self.tree.column('倒计时', width=90)
        self.tree.column('状态', width=60)
        self.tree.pack(fill=tk.BOTH, expand=True)
        
        btn_frame = ttk.Frame(list_frame)
        btn_frame.pack(fill=tk.X, pady=5)
        ttk.Button(btn_frame, text="添加任务", command=self.add_task_dialog).pack(side=tk.LEFT, padx=2)
        ttk.Button(btn_frame, text="删除任务", command=self.delete_task).pack(side=tk.LEFT, padx=2)
        ttk.Button(btn_frame, text="启用/禁用", command=self.toggle_task).pack(side=tk.LEFT, padx=2)
        ttk.Button(btn_frame, text="刷新", command=self.refresh_task_list).pack(side=tk.LEFT, padx=2)
    
    def save_default_countdown(self):
        try:
            value = int(self.countdown_var.get())
        except Exception:
            messagebox.showerror("错误", "请输入 0～60 之间的整数秒数", parent=self)
            return
        if not 0 <= value <= 60:
            messagebox.showerror("错误", "倒计时范围是 0～60 秒", parent=self)
            return
        self.countdown_var.set(value)
        self.parent.set_scheduler_countdown(value)
        self.refresh_task_list()
        messagebox.showinfo(
            "已保存",
            f"定时任务启动倒计时默认值已设为 {value} 秒。\n"
            f"（0 表示不显示倒计时，直接执行）",
            parent=self)
    
    def refresh_task_list(self):
        for item in self.tree.get_children():
            self.tree.delete(item)
        for task in self.scheduler.get_tasks():
            rule_text = {
                'once':    '单次', 'daily': '每日', 'weekly': '每周',
                'monthly': '每月', 'yearly': '每年'
            }.get(task.rule_type, task.rule_type)
            time_str = f"{task.hour:02d}:{task.minute:02d}"
            repeat_str = str(task.repeat_count) if task.repeat_count > 0 else '无限'
            status = '启用' if task.enabled else '禁用'
            if getattr(task, "countdown", -1) is None or task.countdown < 0:
                cd_str = f"默认({getattr(self.parent, 'scheduler_countdown', DEFAULT_SCHEDULER_COUNTDOWN)}s)"
            elif task.countdown == 0:
                cd_str = "不提示"
            else:
                cd_str = f"{task.countdown}s"
            self.tree.insert('', tk.END, values=(
                task.id, task.type_text, task.target_name, rule_text, time_str,
                repeat_str, cd_str, status
            ))
    
    def add_task_dialog(self):
        dialog = tk.Toplevel(self)
        dialog.title("添加定时任务")
        dialog.geometry("430x590")
        _center_window(dialog, self)
        dialog.transient(self)
        dialog.grab_set()
        self._set_window_icon(dialog)  # 修正：现在可以传参了
        
        # 任务类型与执行目标
        ttk.Label(dialog, text="任务类型:").pack(pady=(8, 3))
        type_text_var = tk.StringVar(value="普通脚本")
        type_combo = ttk.Combobox(
            dialog, textvariable=type_text_var,
            values=["普通脚本", "脚本组", "截图流程组", "混合组"],
            state="readonly", width=30)
        type_combo.pack(pady=3)
        
        ttk.Label(dialog, text="执行目标:").pack(pady=(8, 3))
        script_var = tk.StringVar()
        script_combo = ttk.Combobox(dialog, textvariable=script_var,
                                    state="readonly", width=30)
        script_combo.pack(pady=3)
        
        def refresh_targets(event=None):
            type_text = type_text_var.get()
            if type_text == "普通脚本":
                values = self.parent.script_manager.list_scripts()
            elif type_text == "脚本组":
                values = self.parent.script_group_manager.list_groups()
            elif type_text == "截图流程组":
                values = self.parent.screenshot_engine.list_groups()
            elif type_text == "混合组":  # 新增
                values = self.parent.mixed_group_manager.list_groups()
            else:
                values = []
            script_combo["values"] = values
            script_var.set(values[0] if values else "")
        
        type_combo.bind("<<ComboboxSelected>>", refresh_targets)
        refresh_targets()
        
        # 规则类型（修正初始值为中文）
        ttk.Label(dialog, text="重复规则:").pack(pady=5)
        rule_var = tk.StringVar(value='每日')
        rule_combo = ttk.Combobox(dialog, textvariable=rule_var,
                                  values=['单次', '每日', '每周', '每月', '每年'], width=20)
        rule_combo.pack(pady=5)
        
        # 时间
        time_frame = ttk.Frame(dialog)
        time_frame.pack(pady=5)
        ttk.Label(time_frame, text="时间:").pack(side=tk.LEFT)
        hour_var = tk.IntVar(value=0)
        minute_var = tk.IntVar(value=0)
        ttk.Spinbox(time_frame, from_=0, to=23, textvariable=hour_var, width=3).pack(side=tk.LEFT, padx=2)
        ttk.Label(time_frame, text=":").pack(side=tk.LEFT)
        ttk.Spinbox(time_frame, from_=0, to=59, textvariable=minute_var, width=3).pack(side=tk.LEFT, padx=2)
        
        # 每周控件
        weekly_frame = ttk.LabelFrame(dialog, text="每周的星期几（多选）")
        weekly_frame.pack(pady=5, fill=tk.X)
        week_vars = {}
        week_names = ['周一', '周二', '周三', '周四', '周五', '周六', '周日']
        for i, name in enumerate(week_names):
            var = tk.BooleanVar()
            week_vars[i] = var
            ttk.Checkbutton(weekly_frame, text=name, variable=var).pack(side=tk.LEFT, padx=2)
        
        # 每月控件
        monthday_frame = ttk.Frame(dialog)
        monthday_frame.pack(pady=5)
        ttk.Label(monthday_frame, text="每月几号 (1-31):").pack(side=tk.LEFT)
        month_day_var = tk.IntVar(value=1)
        ttk.Spinbox(monthday_frame, from_=1, to=31, textvariable=month_day_var, width=5).pack(side=tk.LEFT, padx=5)
        
        # 每年控件
        yearly_frame = ttk.Frame(dialog)
        yearly_frame.pack(pady=5)
        ttk.Label(yearly_frame, text="每年（月/日）:").pack(side=tk.LEFT)
        year_month_var = tk.IntVar(value=1)
        year_day_var = tk.IntVar(value=1)
        ttk.Spinbox(yearly_frame, from_=1, to=12, textvariable=year_month_var, width=3).pack(side=tk.LEFT)
        ttk.Label(yearly_frame, text="/").pack(side=tk.LEFT)
        ttk.Spinbox(yearly_frame, from_=1, to=31, textvariable=year_day_var, width=3).pack(side=tk.LEFT)
        
        # 重复次数
        repeat_frame = ttk.Frame(dialog)
        repeat_frame.pack(pady=5)
        ttk.Label(repeat_frame, text="执行次数 (0=无限):").pack(side=tk.LEFT)
        repeat_var = tk.IntVar(value=0)
        ttk.Spinbox(repeat_frame, from_=0, to=999, textvariable=repeat_var, width=6).pack(side=tk.LEFT, padx=5)
        
        # 启动倒计时（每个任务可单独设置，默认取全局值）
        countdown_frame = ttk.Frame(dialog)
        countdown_frame.pack(pady=5)
        ttk.Label(countdown_frame, text="触发前倒计时 (秒,0=不提示):").pack(side=tk.LEFT)
        countdown_var = tk.IntVar(
            value=int(getattr(self.parent, "scheduler_countdown", DEFAULT_SCHEDULER_COUNTDOWN)))
        ttk.Spinbox(countdown_frame, from_=0, to=60, textvariable=countdown_var,
                    width=6).pack(side=tk.LEFT, padx=5)
        
        def on_rule_change(*args):
            rule = rule_var.get()
            weekly_frame.pack_forget()
            monthday_frame.pack_forget()
            yearly_frame.pack_forget()
            if rule == '每周':
                weekly_frame.pack(pady=5, fill=tk.X)
            elif rule == '每月':
                monthday_frame.pack(pady=5)
            elif rule == '每年':
                yearly_frame.pack(pady=5)
        
        rule_var.trace('w', on_rule_change)
        on_rule_change()
        
        def confirm():
            target_name = script_var.get().strip()
            type_map = {'普通脚本': 'script', '脚本组': 'script_group', '截图流程组': 'screenshot_group',
                        '混合组':   'mixed_group'}
            task_type = type_map.get(type_text_var.get(), 'script')
            if not target_name:
                messagebox.showerror("错误", "请选择脚本")
                return
            rule_map = {'单次': 'once', '每日': 'daily', '每周': 'weekly', '每月': 'monthly', '每年': 'yearly'}
            rule_type = rule_map[rule_var.get()]
            hour = hour_var.get()
            minute = minute_var.get()
            repeat_count = repeat_var.get()
            weekdays = []
            month_day = None
            year_month_day = None
            if rule_type == 'weekly':
                weekdays = [i for i, var in week_vars.items() if var.get()]
                if not weekdays:
                    messagebox.showerror("错误", "请至少选择一个星期几")
                    return
            elif rule_type == 'monthly':
                month_day = month_day_var.get()
            elif rule_type == 'yearly':
                year_month_day = (year_month_var.get(), year_day_var.get())
            task = ScheduledTask(
                task_id=-1, target_name=target_name, task_type=task_type, rule_type=rule_type,
                hour=hour, minute=minute, weekdays=weekdays,
                month_day=month_day, year_month_day=year_month_day,
                repeat_count=repeat_count, enabled=True,
                countdown=countdown_var.get()
            )
            dialog.destroy()  # 先关闭对话框
            self.scheduler.add_task(task)  # 再添加任务（异步保存，不会卡死）
            self.refresh_task_list()
        
        ttk.Button(dialog, text="确定", command=confirm).pack(pady=10)
    
    def delete_task(self):
        selected = self.tree.selection()
        if not selected:
            return
        task_id = int(self.tree.item(selected[0])['values'][0])
        if messagebox.askyesno("确认", f"确定删除任务 ID={task_id} 吗？"):
            self.scheduler.remove_task(task_id)
            self.refresh_task_list()
    
    def toggle_task(self):
        selected = self.tree.selection()
        if not selected:
            return
        task_id = int(self.tree.item(selected[0])['values'][0])
        with self.scheduler.lock:
            for task in self.scheduler.tasks:
                if task.id == task_id:
                    task.enabled = not task.enabled
                    threading.Thread(target=self.scheduler.save_tasks, daemon=True).start()
                    break
        self.refresh_task_list()


# ---------- 主应用 ----------
class AutomationApp(tk.Tk):
    def __init__(self):
        super().__init__()
        
        # 获取图标绝对路径
        self.icon_path = self.get_icon_path()
        
        # 设置窗口图标
        self.set_window_icon()
        
        self.completed = False  # 添加一个标志位，用于确保“所有脚本执行完毕”日志只显示一次
        
        # 新增速度变量初始化
        self.speed_var = tk.IntVar(value=1)  # 默认1倍速
        
        # 应用设置（跨会话保存）
        self.app_settings = load_app_settings()
        try:
            value = int(self.app_settings.get("scheduler_countdown", DEFAULT_SCHEDULER_COUNTDOWN))
        except Exception:
            value = DEFAULT_SCHEDULER_COUNTDOWN
        self.scheduler_countdown = max(0, min(60, value))
        
        # 按键触发（截图顺序识别点击）：软件自己发出的按键需要忽略
        self.synthetic_input_depth = 0
        self.trigger_listener = None
        self.trigger_enabled = False
        self.trigger_steps = []
        self.trigger_pressed = set()
        self.trigger_fired = False
        # 单步防死机超时（秒），默认 3 分钟：卡住时尽快让出运行状态给定时任务
        try:
            timeout_minutes = float(self.app_settings.get("screenshot_step_timeout_minutes", 3))
        except Exception:
            timeout_minutes = 3.0
        self.screenshot_step_timeout_minutes = max(0.0, min(120.0, timeout_minutes))
        
        # 在初始化时设置DPI感知
        if sys.platform == "win32":
            set_dpi_awareness()
            self.dpi_scaler = DPIScaler()
            self.dpi_scale = self.dpi_scaler.get_scaling_factor()
        else:
            self.dpi_scale = 1.0
        
        # 添加DPI缩放属性
        self.recording_scale = 1.0  # 录制时的缩放比例
        self.current_scale = self.dpi_scale  # 当前缩放比例

        # 界面字体缩放（适配不同设备）：相对系统默认的倍率，启动时应用，
        # 顶栏「字体」下拉框可实时调整并保存
        try:
            font_scale = float(self.app_settings.get("font_scale", 1.0))
        except Exception:
            font_scale = 1.0
        self.font_scale = max(0.7, min(2.0, font_scale))
        try:
            self._base_tk_scaling = float(self.tk.call('tk', 'scaling'))
            self.tk.call('tk', 'scaling', self._base_tk_scaling * self.font_scale)
        except Exception:
            self._base_tk_scaling = 1.3333

        self.title(f"喵想奇记 v{APP_VERSION} - 版权所有 © 爱吃蟹黄先生")

        # 启动后尽快：清理更新遗留 → 弹「本次更新内容」→ 后台检查新版本
        # （尽早检查，让更新提示赶在用户开始跑脚本之前出现）
        self.after(1000, self._startup_update_housekeeping)
        
        screen_w = self.winfo_screenwidth()
        screen_h = self.winfo_screenheight()
        self.minsize(900, 600)  # 设置最小尺寸
        # 每次启动都铺满全屏（最大化），避免窗口偏小、内容被截断
        self._apply_maximized_launch(screen_w, screen_h)
        # 首帧渲染后再兜底一次（个别环境下 zoomed 需要窗口映射后才生效）
        self.after(150, lambda: self._apply_maximized_launch(
            self.winfo_screenwidth(), self.winfo_screenheight()))
        
        # 配置grid布局权重
        self.grid_rowconfigure(0, weight=1)
        self.grid_columnconfigure(0, weight=1)
        
        self.search_lock = Lock()
        
        self.drag_data = {'item': None, 'index': None}  # 添加这行
        
        # 新增自动继续变量
        self.auto_continue_var = tk.BooleanVar(value=False)
        
        self.queue_paused = False  # 新增队列暂停状态
        self.current_script_index = 0  # 当前执行脚本索引
        
        self.recorder = ScriptRecorder(dpi_scale=self.dpi_scale)
        self.player = ScriptPlayer(dpi_scale=self.dpi_scale, app=self)
        self.player.app = self
        self.script_manager = ScriptManager()
        self.script_group_manager = ScriptGroupManager()
        self.mixed_group_manager = MixedGroupManager()
        self.expanded_groups = set()
        self.active_group_session = None
        self._mixed_group_session = None
        
        # 截图顺序点击模式
        self.screenshot_engine = ScreenshotClickEngine(self)
        self.screenshot_engine.step_timeout_seconds = self.screenshot_step_timeout_minutes * 60
        self.screenshot_engine.max_skip_streak = max(0, int(self.app_settings.get("screenshot_max_skip_streak", 10) or 0))
        self._apply_jitter_to_engine()
        
        self.current_queue = []
        self.setup_ui()
        
        self.refresh_script_list()  # 添加这行初始化刷新
        self.setup_hotkeys()
        # 恢复上次启用的按键触发
        if self.app_settings.get("screenshot_trigger_enabled"):
            self.after(800, self.enable_trigger_key)
        self.protocol("WM_DELETE_WINDOW", self.on_close)
        
        self.total_events = 0  # 队列总事件数
        self.processed_events = 0  # 已处理事件数
        
        self.bind("<Configure>", self.on_window_resize)
        
        # 添加退出处理
        self.protocol("WM_DELETE_WINDOW", self.on_close)
        
        # 确保热键监听器在类中作为实例变量
        self.hotkey_listener = None
        
        # 图像匹配器
        self.image_matcher = ImageMatcher()
        
        # 设置提示内容
        help_text = """快捷键说明：
        ctrl+alt+F1   - 重新执行
        ctrl+alt+F7   - 暂停执行
        ctrl+alt+F8   - 继续执行
        ctrl+alt+F9   - 开始/停止录制
        ctrl+alt+F10 - 保存录制
        ctrl+alt+F11 - 开始执行脚本
        ctrl+alt+F12 - 停止执行

        脚本组说明：
        未勾选“自动继续”时，脚本组每执行完一个脚本会暂停。
        再次按 Ctrl+Alt+F11 才会继续执行下一个脚本。
        勾选“自动继续”后，脚本组会连续执行完所有脚本。

        定时任务说明：
        任务触发前会显示置顶倒计时（默认 3 秒，可在“定时任务管理”里修改），
        倒计时期间可以点“取消本次”跳过这一轮，不影响下一次执行。

        截图流程说明：
        每张截图识别成功后的操作可选鼠标点击，也可选键盘按键（如 enter、ctrl+s、
        多个动作用逗号分隔）或输入文本（支持中文），不再只能点鼠标。

        按键触发说明：
        在“截图顺序识别点击”里填好触发键（如 ctrl+alt+1）并点“启用按键触发”后，
        每按一次该键，当前截图组就会立刻从第一个任务重新执行；软件自己发出的
        按键会被自动过滤，不会误触发。

        防死机保护：
        任一截图步骤连续 5 分钟没有识别成功，会自动停止当前任务（可在界面调整）。
        """
        Tooltip(self.help_icon, help_text)
        
        # 初始化定时任务调度器
        self.scheduler = TaskScheduler(self)
        self.scheduler.start()

        # 初始化手机联动（电脑 <-> 手机 云端信箱）
        self.phone_link = None
        if _phone_link is not None:
            try:
                self.phone_link = _phone_link.PhoneLink(self, self.app_settings)
                # 首次启用时若无配对码，自动生成一枚（联动暂时停用期间不处理）
                if (not _phone_link.PHONE_LINK_DISABLED
                        and self.app_settings.get(_phone_link.SETTING_ENABLED)
                        and not self.app_settings.get(_phone_link.SETTING_PAIR_CODE)):
                    self.app_settings[_phone_link.SETTING_PAIR_CODE] = _phone_link.new_pair_code()
                self.phone_link.start()
            except Exception as e:
                self.log_message("手机联动初始化失败：%s" % e)
                self.phone_link = None

        # 保持唤醒（防空闲自动锁屏）：主线程每秒判决一次，任务运行时锁住唤醒状态
        self.keep_awake_enabled = bool(self.app_settings.get("keep_awake_enabled", True))
        self._keep_awake_active = False        # 当前是否已向系统申请保持唤醒
        self._last_task_signal = 0.0           # 最近一次任务活动时间戳（补齐混合组间隙盲点）
        self.after(1000, self._keep_awake_tick)

    def save_phone_link_settings(self):
        """供 PhoneLink 回调：把联动设置持久化到 app_settings.json。"""
        try:
            save_app_settings(self.app_settings)
        except Exception as e:
            self.log_message("保存手机联动设置失败：%s" % e)

    def open_phone_link_dialog(self):
        """弹出「手机联动 / 电脑联动」配置窗口：本机设置 + 设备（电脑↔电脑遥控）。"""
        if _phone_link is None or self.phone_link is None:
            messagebox.showerror("手机联动不可用", "联动模块未能加载，请检查安装。")
            return
        # v1.10.7：暂时关闭整个手机/电脑联动以节省云服务资源点。
        # 入口给出明确说明，不再打开可配置的联动窗口，也不产生任何云端请求。
        if _phone_link.PHONE_LINK_DISABLED:
            messagebox.showinfo(
                "手机联动已暂时关闭",
                "为节省云服务资源点，v1.10.7 起暂时关闭整个手机/电脑联动功能：\n"
                "· 手机/其他电脑无法再操控本机，也不再上报任务通知、心跳；\n"
                "· 本机不启动云端轮询，不发起任何云端请求；\n"
                "· 原有配对码、设备列表和任务设置均完整保留，日后恢复功能无需重新配置。\n\n"
                "本机自动化任务、截图识别、定时任务等全部功能不受影响。",
                parent=self
            )
            return
        link = self.phone_link
        dlg = tk.Toplevel(self)
        dlg.title("联动设置")
        dlg.transient(self)
        dlg.resizable(True, True)
        # 大窗口：设备页有「任务组 + 通知」双栏，小窗口下脚本名/通知被挤成
        # 两三行还要手动拉大。按屏幕自适应给足初始空间（Win7 1366x768 也能放下）。
        try:
            sw, sh = dlg.winfo_screenwidth(), dlg.winfo_screenheight()
            win_w = min(1180, max(880, sw - 120))
            win_h = min(840, max(640, sh - 120))
            dlg.geometry("%dx%d" % (win_w, win_h))
            dlg.geometry("+%d+%d" % (max(0, (sw - win_w) // 2),
                                     max(0, (sh - win_h) // 2 - 20)))
        except Exception:
            dlg.geometry("1080x760")
        dlg.minsize(880, 620)
        dlg.columnconfigure(0, weight=1)
        dlg.rowconfigure(1, weight=1)

        ttk.Label(dlg, text="电脑 · 手机 双向联动（通知 + 远程执行）",
                  font=('微软雅黑', 11, 'bold')).grid(
            row=0, column=0, sticky="w", padx=10, pady=(10, 4))

        nb = ttk.Notebook(dlg)
        nb.grid(row=1, column=0, sticky="nsew", padx=10, pady=4)
        page_local = ttk.Frame(nb)
        page_dev = ttk.Frame(nb)
        nb.add(page_local, text="  本机设置（被手机/其他电脑控制）  ")
        nb.add(page_dev, text="  设备（遥控其他电脑）  ")

        # ==================== 页1：本机设置 ====================
        page_local.columnconfigure(1, weight=1)
        pad = {"padx": 8, "pady": 6}
        enabled_var = tk.BooleanVar(value=bool(self.app_settings.get(_phone_link.SETTING_ENABLED)))
        pair_var = tk.StringVar(value=self.app_settings.get(_phone_link.SETTING_PAIR_CODE, ""))
        name_var = tk.StringVar(value=link.local_name if link.local_name != "未命名设备" else "")
        status_var = tk.StringVar(value=link.status_text())

        ttk.Checkbutton(page_local, text="启用联动（允许手机/其他电脑控制本机、并上报本机任务通知）",
                        variable=enabled_var).grid(row=0, column=0, columnspan=3, sticky="w", **pad)
        ttk.Label(page_local, text="本机配对码：").grid(row=1, column=0, sticky="e", **pad)
        pair_entry = ttk.Entry(page_local, textvariable=pair_var, width=20, font=('Consolas', 11))
        pair_entry.grid(row=1, column=1, sticky="ew", **pad)
        ttk.Button(page_local, text="生成新配对码",
                   command=lambda: pair_var.set(_phone_link.new_pair_code())).grid(row=1, column=2, **pad)
        ttk.Label(page_local, text="本机名称：").grid(row=2, column=0, sticky="e", **pad)
        ttk.Entry(page_local, textvariable=name_var, width=24).grid(
            row=2, column=1, columnspan=2, sticky="ew", **pad)
        ttk.Label(page_local, text="（遥控别的电脑时，对方通知里会显示这个名字）",
                  foreground='#888888').grid(row=3, column=1, columnspan=2, sticky="w", padx=8)
        ttk.Label(page_local, text="状态：").grid(row=4, column=0, sticky="e", **pad)
        ttk.Label(page_local, textvariable=status_var, foreground='#0078d4').grid(
            row=4, column=1, columnspan=2, sticky="w", **pad)

        tip = ("使用步骤：\n"
               "1. 点「生成新配对码」，记住这串码（如 AB3D7K9M）；\n"
               "2. 在手机 App 或另一台电脑的「设备」页填同一个配对码；\n"
               "3. 勾选「启用联动」并保存；\n"
               "4. 本机任务完成/失败会自动通知对端；对端点任务组可远程让本机执行。\n"
               "提示：配对码就是钥匙，不要告诉别人。")
        ttk.Label(page_local, text=tip, justify=tk.LEFT, foreground='#555555').grid(
            row=5, column=0, columnspan=3, sticky="w", padx=8, pady=(2, 8))

        local_btn = ttk.Frame(page_local)
        local_btn.grid(row=6, column=0, columnspan=3, sticky="e", padx=8, pady=(0, 8))

        def do_save_local():
            code = pair_var.get().strip().upper()
            if enabled_var.get() and not code:
                messagebox.showwarning("提示", "请先生成或填写配对码。", parent=dlg)
                return
            link.set_enabled(enabled_var.get())
            link.set_pair_code(code)
            self.app_settings[_phone_link.SETTING_LOCAL_NAME] = name_var.get().strip()
            self.save_phone_link_settings()
            if enabled_var.get():
                link.sync_group_list()
            status_var.set(link.status_text())
            self.log_message("联动设置已保存（%s）" %
                             ("已启用" if enabled_var.get() else "已关闭"))
            messagebox.showinfo("已保存", "本机联动设置已保存。", parent=dlg)

        def do_clear_local():
            if not messagebox.askyesno("确认", "清空本配对码在云端的全部消息？\n"
                                                "（不影响你的任务数据）", parent=dlg):
                return
            ok, _ = _phone_link.CloudMailbox(pair_var.get().strip().upper()).clear_own()
            messagebox.showinfo("完成", "云端消息已清空。" if ok else "清空失败，请检查网络。", parent=dlg)

        ttk.Button(local_btn, text="清空本机云端消息", command=do_clear_local).pack(side=tk.LEFT, padx=4)
        ttk.Button(local_btn, text="保存本机设置", style='Primary.TButton',
                   command=do_save_local).pack(side=tk.RIGHT, padx=4)

        # ==================== 页2：设备（遥控其他电脑） ====================
        self._build_device_page(page_dev, link, dlg)

        close_row = ttk.Frame(dlg)
        close_row.grid(row=2, column=0, sticky="e", padx=10, pady=(0, 10))
        ttk.Button(close_row, text="关闭", command=dlg.destroy).pack(side=tk.RIGHT, padx=4)

    def _build_device_page(self, parent, link, dlg):
        """构造「设备」页：设备选择 + 状态/任务组/通知（后台线程读取）。"""
        parent.columnconfigure(0, weight=1)
        parent.rowconfigure(3, weight=1)
        pad = {"padx": 8, "pady": 5}

        ttk.Label(parent, text="添加其他电脑的配对码，即可在这里查看它的任务组并远程遥控它执行。",
                  foreground='#555555', wraplength=900, justify=tk.LEFT).grid(
            row=0, column=0, columnspan=4, sticky="w", **pad)

        dev_var = tk.StringVar()
        dev_combo = ttk.Combobox(parent, textvariable=dev_var, state="readonly", width=24)

        def device_labels():
            devs = link.get_devices()
            labels = ["%s（%s）" % (d["name"], d["code"][:4] + "****") for d in devs]
            return devs, labels

        def refresh_device_list(select_code=None):
            devs, labels = device_labels()
            dev_combo["values"] = labels
            active = select_code or link.active_device_code
            idx = next((i for i, d in enumerate(devs) if d["code"] == active), 0)
            if labels:
                dev_combo.current(idx)
                dev_var.set(labels[idx])
            else:
                dev_var.set("")
            return devs, idx

        ttk.Label(parent, text="当前设备：").grid(row=1, column=0, sticky="e", **pad)
        dev_combo.grid(row=1, column=1, sticky="ew", **pad)

        def on_pick(event=None):
            devs = link.get_devices()
            labels = [("%s（%s）" % (d["name"], d["code"][:4] + "****")) for d in devs]
            idx = labels.index(dev_var.get()) if dev_var.get() in labels else -1
            if idx >= 0:
                link.set_active_device(devs[idx]["code"])
                load_snapshot()

        dev_combo.bind("<<ComboboxSelected>>", on_pick)

        dev_ops = ttk.Frame(parent)
        dev_ops.grid(row=1, column=2, columnspan=2, sticky="ew", **pad)

        def do_add():
            sub = tk.Toplevel(dlg)
            sub.title("添加设备")
            sub.transient(dlg)
            sub.resizable(False, False)
            sub.columnconfigure(1, weight=1)
            ttk.Label(sub, text="设备名称：").grid(row=0, column=0, sticky="e", **pad)
            name_e = ttk.Entry(sub, width=22)
            name_e.grid(row=0, column=1, sticky="ew", **pad)
            ttk.Label(sub, text="配对码：").grid(row=1, column=0, sticky="e", **pad)
            code_e = ttk.Entry(sub, width=22, font=('Consolas', 11))
            code_e.grid(row=1, column=1, sticky="ew", **pad)
            ttk.Label(sub, text="（在对方电脑「本机设置」里生成）", foreground='#888888').grid(
                row=2, column=1, sticky="w", **pad)

            def confirm():
                ok, msg = link.add_device(code_e.get(), name_e.get())
                if not ok:
                    messagebox.showwarning("提示", msg, parent=sub)
                    return
                refresh_device_list(link.active_device_code)
                sub.destroy()
                load_snapshot()
                self.log_message("联动：添加设备 %s" % msg)

            ttk.Button(sub, text="添加并切换", style='Primary.TButton', command=confirm).grid(
                row=3, column=0, columnspan=2, sticky="e", padx=8, pady=8)

        def do_remove():
            code = link.active_device_code
            if not code:
                messagebox.showinfo("提示", "没有可删除的设备。", parent=dlg)
                return
            if not messagebox.askyesno("确认", "删除设备「%s」？" % link.active_device_name(code), parent=dlg):
                return
            link.remove_device(code)
            refresh_device_list()
            load_snapshot()

        def do_rename():
            code = link.active_device_code
            if not code:
                messagebox.showinfo("提示", "请先选择设备。", parent=dlg)
                return
            cur = link.active_device_name(code)
            val = simpledialog.askstring("重命名设备", "新名称：", initialvalue=cur, parent=dlg)
            if val and val.strip():
                link.rename_device(code, val.strip())
                refresh_device_list(code)

        ttk.Button(dev_ops, text="＋添加", command=do_add).pack(side=tk.LEFT, padx=2)
        ttk.Button(dev_ops, text="改名", command=do_rename).pack(side=tk.LEFT, padx=2)
        ttk.Button(dev_ops, text="删除", command=do_remove).pack(side=tk.LEFT, padx=2)

        # 状态行
        dev_status_var = tk.StringVar(value="状态：请先添加设备")
        ttk.Label(parent, textvariable=dev_status_var, foreground='#0078d4').grid(
            row=2, column=0, columnspan=4, sticky="w", **pad)

        # 任务组 + 通知 双栏
        paned = ttk.PanedWindow(parent, orient=tk.HORIZONTAL)
        paned.grid(row=3, column=0, columnspan=4, sticky="nsew", padx=8, pady=4)
        left = ttk.Frame(paned)
        right = ttk.Frame(paned)
        paned.add(left, weight=1)
        paned.add(right, weight=1)

        ttk.Label(left, text="远程执行（点一下让该电脑执行）",
                  font=('微软雅黑', 9, 'bold')).pack(anchor="w", pady=(2, 4))
        task_canvas_frame = ttk.Frame(left)
        task_canvas_frame.pack(fill=tk.BOTH, expand=True)
        task_canvas = tk.Canvas(task_canvas_frame, height=300, highlightthickness=0)
        task_scroll = ttk.Scrollbar(task_canvas_frame, orient=tk.VERTICAL, command=task_canvas.yview)
        task_canvas.configure(yscrollcommand=task_scroll.set)
        task_canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        task_scroll.pack(side=tk.RIGHT, fill=tk.Y)
        task_inner = ttk.Frame(task_canvas)
        task_canvas.create_window((0, 0), window=task_inner, anchor="nw")
        task_inner.bind("<Configure>", lambda e: task_canvas.configure(scrollregion=task_canvas.bbox("all")))

        ttk.Label(right, text="最近任务通知",
                  font=('微软雅黑', 9, 'bold')).pack(anchor="w", pady=(2, 4))
        notify_canvas_frame = ttk.Frame(right)
        notify_canvas_frame.pack(fill=tk.BOTH, expand=True)
        notify_canvas = tk.Canvas(notify_canvas_frame, height=300, highlightthickness=0)
        notify_scroll = ttk.Scrollbar(notify_canvas_frame, orient=tk.VERTICAL, command=notify_canvas.yview)
        notify_canvas.configure(yscrollcommand=notify_scroll.set)
        notify_canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        notify_scroll.pack(side=tk.RIGHT, fill=tk.Y)
        notify_inner = ttk.Frame(notify_canvas)
        notify_canvas.create_window((0, 0), window=notify_inner, anchor="nw")
        notify_inner.bind("<Configure>", lambda e: notify_canvas.configure(scrollregion=notify_canvas.bbox("all")))

        def on_run_group(gt, gn, glabel):
            code = link.active_device_code
            if not code:
                messagebox.showinfo("提示", "请先选择设备。", parent=dlg)
                return
            if not messagebox.askyesno("远程执行",
                                       "让「%s」立即执行：\n%s「%s」？\n\n（对方正在跑其他任务时会忽略本次指令）"
                                       % (link.active_device_name(code), glabel, gn), parent=dlg):
                return
            ok, err = link.send_device_command(code, gt, gn)
            if ok:
                messagebox.showinfo("已发送", "指令已发给「%s」，对方空闲时会执行。" %
                                    link.active_device_name(code), parent=dlg)
                self.log_message("联动：遥控 %s 执行 [%s]" % (link.active_device_name(code), gn))
            else:
                messagebox.showerror("发送失败", "指令发送失败：%s" % err, parent=dlg)

        def render_snapshot(snap):
            # 主线程渲染
            if not snap.get("ok"):
                dev_status_var.set("状态：%s" % snap.get("error", "读取失败"))
            else:
                mins = snap.get("minutes_ago")
                online = snap.get("online")
                if online:
                    dev_status_var.set("状态：● %s 在线（心跳 %s 分钟前）" %
                                       (snap["name"], mins))
                elif mins is not None:
                    dev_status_var.set("状态：○ %s 可能离线（心跳 %s 分钟前）" %
                                       (snap["name"], mins))
                else:
                    dev_status_var.set("状态：未发现「%s」的联动心跳（请确认对方已启用联动）" % snap["name"])

            for w in task_inner.winfo_children():
                w.destroy()
            groups = snap.get("groups", [])
            if not groups:
                ttk.Label(task_inner, text="该设备暂无任务组清单。\n（请对方开启联动并保存一次设置）",
                          foreground='#888888', wraplength=250, justify=tk.LEFT).pack(anchor="w", pady=4)
            else:
                order = {"screenshot_group": 0, "group": 1, "mixed_group": 2, "script": 3}
                for g in sorted(groups, key=lambda x: order.get(x.get("type", ""), 9)):
                    gt = g.get("type", "")
                    gn = g.get("name", "")
                    gl = g.get("label", "任务")
                    ttk.Button(task_inner, text="▸ %s：%s" % (gl, gn),
                               command=lambda a=gt, b=gn, c=gl: on_run_group(a, b, c)).pack(
                        fill=tk.X, pady=2)

            for w in notify_inner.winfo_children():
                w.destroy()
            notices = snap.get("notifications", [])
            if not notices:
                ttk.Label(notify_inner, text="该设备暂无任务通知记录", foreground='#888888').pack(anchor="w", pady=4)
            else:
                target_name = snap.get("name", "该设备")
                for n in notices:
                    is_fail = n.get("type") == _phone_link.MSG_TASK_FAILED
                    icon = "✗" if is_fail else "✓"
                    fgc = '#C00000' if is_fail else '#1E7B34'
                    # 时间：明确知道通知是何时发生的
                    time_s = _format_cloud_time(n.get("created_at", ""))
                    # 谁控制谁：被控端上报任务时带了 controlled_by 就显示
                    # 「控制方 → 目标设备」，否则说明是本机自己跑的。
                    src = n.get("controlled_by") or {}
                    src_name = str(src.get("name") or "").strip()
                    if src_name:
                        route = "%s → %s" % (src_name, target_name)
                    else:
                        route = "%s（本机执行）" % target_name
                    head = "%s %s  %s" % (icon, time_s, route)
                    txt = "%s\n%s：%s" % (head, n.get("title", ""), n.get("content", ""))
                    ttk.Label(notify_inner, text=txt, foreground=fgc, wraplength=440,
                              justify=tk.LEFT).pack(anchor="w", pady=3)

        def load_snapshot():
            code = link.active_device_code
            if not code:
                dev_status_var.set("状态：请先添加设备（点「＋添加」）")
                render_snapshot({"ok": False, "error": "请先添加设备"})
                return
            dev_status_var.set("状态：读取中…")

            def worker():
                snap = link.fetch_device_snapshot(code)
                try:
                    self.after(0, lambda: render_snapshot(snap))
                except Exception:
                    pass

            threading.Thread(target=worker, daemon=True).start()

        def do_refresh():
            refresh_device_list()
            load_snapshot()

        ttk.Button(parent, text="↻ 刷新设备数据", command=do_refresh).grid(
            row=4, column=0, columnspan=4, sticky="w", **pad)

        refresh_device_list()
        load_snapshot()

    def get_icon_path(self):
        """获取图标的绝对路径"""
        try:
            # 如果是打包后的exe文件
            if getattr(sys, 'frozen', False):
                script_dir = os.path.dirname(sys.executable)
            else:
                # 如果是开发时的脚本
                script_dir = os.path.dirname(os.path.abspath(__file__))
            
            # 构建图标的绝对路径
            icon_path = os.path.join(script_dir, "app_icon.ico")
            
            # 检查图标文件是否存在
            if not os.path.exists(icon_path):
                # 如果图标文件不存在，创建一个简单的临时图标
                self.create_temp_icon(icon_path)
            
            return icon_path
        except Exception as e:
            print(f"获取图标路径时出错: {e}")
            return None
    
    def create_temp_icon(self, icon_path):
        """创建一个简单的临时图标"""
        try:
            # 创建一个简单的16x16像素图标
            img = Image.new('RGB', (16, 16), color='#0078d4')
            img.save(icon_path, format='ICO')
        except Exception as e:
            print(f"创建临时图标时出错: {e}")
    
    def set_window_icon(self):
        """设置窗口图标（兼容模式）"""
        try:
            if self.icon_path and os.path.exists(self.icon_path):
                # 方法1：使用 iconbitmap（Windows 最稳定）
                self.iconbitmap(self.icon_path)
                # 方法2：尝试 PhotoImage（若失败忽略）
                try:
                    self.icon_image = tk.PhotoImage(file=self.icon_path)
                    self.tk.call('wm', 'iconphoto', self._w, self.icon_image)
                except Exception as e:
                    # PhotoImage 失败不影响 iconbitmap
                    pass
                # 递归设置子窗口（可选）
                self._set_all_children_icons()
        except Exception as e:
            print(f"设置图标时出错（已忽略）: {e}")
    
    def _set_all_children_icons(self):
        """递归设置所有子窗口的图标"""
        for child in self.winfo_children():
            try:
                child.iconbitmap(self.icon_path)
                try:
                    child.tk.call('wm', 'iconphoto', child._w, tk.PhotoImage(file=self.icon_path))
                except:
                    pass
                self._set_all_children_icons(child)
            except:
                pass
    
    # =========================
    # 截图点击模式 UI 逻辑
    # =========================
    
    def create_mixed_group_dialog(self):
        """创建混合组对话框"""
        # 获取可用资源
        scripts = self.script_manager.list_scripts()
        script_groups = self.script_group_manager.list_groups()
        screenshot_groups = self.screenshot_engine.list_groups()
        # 截图任务不能直接列表，需要用户选择组和任务，通过对话框实现
        
        dialog = tk.Toplevel(self)
        dialog.title("新建混合组")
        dialog.geometry("700x600")
        _center_window(dialog, self)
        dialog.transient(self)
        dialog.grab_set()
        self._set_window_icon(dialog)
        
        # 组名
        ttk.Label(dialog, text="混合组名称：").pack(pady=5)
        name_var = tk.StringVar(value="新混合组")
        ttk.Entry(dialog, textvariable=name_var, width=40).pack(pady=5)
        
        # 组提醒
        ttk.Label(dialog, text="执行前提醒内容（组级别）：").pack(pady=5)
        notice_text = tk.Text(dialog, height=4, width=60)
        notice_text.insert(tk.END, "执行本混合组前，请确认目标环境已就绪。")
        notice_text.pack(pady=5)
        
        # 步骤列表
        step_frame = ttk.LabelFrame(dialog, text="步骤列表（从上到下执行）", padding=5)
        step_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=5)
        
        step_listbox = tk.Listbox(step_frame, selectmode=tk.SINGLE, font=('微软雅黑', 10))
        step_listbox.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        
        scroll = ttk.Scrollbar(step_frame, orient=tk.VERTICAL, command=step_listbox.yview)
        scroll.pack(side=tk.RIGHT, fill=tk.Y)
        step_listbox.config(yscrollcommand=scroll.set)
        
        # 存储步骤数据
        steps = []  # 每个元素为 dict
        
        def refresh_step_list():
            step_listbox.delete(0, tk.END)
            for idx, step in enumerate(steps, 1):
                stype = step.get("type")
                if stype == "script":
                    desc = f"脚本: {step.get('name')}"
                elif stype == "script_group":
                    desc = f"脚本组: {step.get('name')}"
                elif stype == "screenshot_group":
                    desc = f"截图组: {step.get('name')}"
                elif stype == "screenshot_task":
                    desc = f"截图任务: {step.get('display', '任务')} (组:{step.get('group_name')})"
                else:
                    desc = f"步骤{idx}: 未知"
                step_listbox.insert(tk.END, f"{idx}. {desc}")
        
        # 添加步骤的辅助函数
        def add_script_step():
            if not scripts:
                messagebox.showinfo("提示", "没有可用的普通脚本", parent=dialog)
                return
            script_name = self._select_from_list("选择脚本", scripts, parent=dialog)
            if script_name:
                settings = self._show_step_settings_dialog("脚本", script_name, parent=dialog)
                if settings is not None:
                    wait, auto = settings
                    steps.append({
                        "type":          "script",
                        "name":          script_name,
                        "wait_seconds":  wait,
                        "auto_continue": auto
                    })
                    refresh_step_list()
        
        def add_script_group_step():
            if not script_groups:
                messagebox.showinfo("提示", "没有可用的脚本组", parent=dialog)
                return
            group_name = self._select_from_list("选择脚本组", script_groups, parent=dialog)
            if group_name:
                settings = self._show_step_settings_dialog("脚本组", group_name, parent=dialog)
                if settings is not None:
                    wait, auto = settings
                    steps.append({
                        "type":          "script_group",
                        "name":          group_name,
                        "wait_seconds":  wait,
                        "auto_continue": auto
                    })
                    refresh_step_list()
        
        def add_screenshot_group_step():
            if not screenshot_groups:
                messagebox.showinfo("提示", "没有可用的截图组", parent=dialog)
                return
            group_name = self._select_from_list("选择截图组", screenshot_groups, parent=dialog)
            if group_name:
                settings = self._show_step_settings_dialog("截图组", group_name, parent=dialog)
                if settings is not None:
                    wait, auto = settings
                    steps.append({
                        "type":          "screenshot_group",
                        "name":          group_name,
                        "wait_seconds":  wait,
                        "auto_continue": auto
                    })
                    refresh_step_list()
        
        def add_screenshot_task_step():
            if not screenshot_groups:
                messagebox.showinfo("提示", "没有可用的截图组", parent=dialog)
                return
            group_name = self._select_from_list("选择截图组", screenshot_groups, parent=dialog)
            if not group_name:
                return
            if not self.screenshot_engine.set_active_group(group_name):
                messagebox.showerror("错误", "无法切换到该组", parent=dialog)
                return
            tasks = self.screenshot_engine.tasks
            if not tasks:
                messagebox.showinfo("提示", "该截图组没有任务", parent=dialog)
                return
            task_display_list = [f"{i + 1}. {task.get('display_name', f'任务{i + 1}')}" for i, task in enumerate(tasks)]
            selected_display = self._select_from_list("选择截图任务", task_display_list, parent=dialog)
            if not selected_display:
                return
            try:
                idx = int(selected_display.split('.')[0]) - 1
                if idx < 0 or idx >= len(tasks):
                    raise ValueError
            except:
                messagebox.showerror("错误", "无效选择", parent=dialog)
                return
            task = tasks[idx]
            task_name = task.get('display_name', f'任务{idx + 1}')
            settings = self._show_step_settings_dialog("截图任务", task_name, parent=dialog)
            if settings is not None:
                wait, auto = settings
                steps.append({
                    "type":          "screenshot_task",
                    "group_name":    group_name,
                    "task_index":    idx,
                    "display":       task_name,
                    "wait_seconds":  wait,
                    "auto_continue": auto
                })
                refresh_step_list()
        
        # 操作按钮
        btn_frame = ttk.Frame(dialog)
        btn_frame.pack(fill=tk.X, pady=5)
        
        ttk.Button(btn_frame, text="添加脚本", command=add_script_step).pack(side=tk.LEFT, padx=2)
        ttk.Button(btn_frame, text="添加脚本组", command=add_script_group_step).pack(side=tk.LEFT, padx=2)
        ttk.Button(btn_frame, text="添加截图组", command=add_screenshot_group_step).pack(side=tk.LEFT, padx=2)
        ttk.Button(btn_frame, text="添加截图任务", command=add_screenshot_task_step).pack(side=tk.LEFT, padx=2)
        
        def remove_step():
            sel = step_listbox.curselection()
            if not sel:
                return
            idx = sel[0]
            del steps[idx]
            refresh_step_list()
        
        def move_up():
            sel = step_listbox.curselection()
            if not sel or sel[0] == 0:
                return
            i = sel[0]
            steps[i - 1], steps[i] = steps[i], steps[i - 1]
            refresh_step_list()
            step_listbox.selection_set(i - 1)
        
        def move_down():
            sel = step_listbox.curselection()
            if not sel or sel[0] >= len(steps) - 1:
                return
            i = sel[0]
            steps[i + 1], steps[i] = steps[i], steps[i + 1]
            refresh_step_list()
            step_listbox.selection_set(i + 1)
        
        ttk.Button(btn_frame, text="移除步骤", command=remove_step).pack(side=tk.LEFT, padx=2)
        ttk.Button(btn_frame, text="上移", command=move_up).pack(side=tk.LEFT, padx=2)
        ttk.Button(btn_frame, text="下移", command=move_down).pack(side=tk.LEFT, padx=2)
        
        def confirm():
            group_name = name_var.get().strip()
            if not group_name:
                messagebox.showerror("错误", "请输入组名")
                return
            if not steps:
                messagebox.showerror("错误", "请至少添加一个步骤")
                return
            notice = notice_text.get("1.0", tk.END).strip()
            self.mixed_group_manager.save_group(group_name, steps, notice)
            self.refresh_script_list()
            self.log_message(f"已创建混合组：{group_name}")
            dialog.destroy()
        
        ttk.Button(dialog, text="保存混合组", style="Primary.TButton", command=confirm).pack(pady=10)
    
    def edit_mixed_group(self):
        """编辑混合组"""
        selected = self.script_list.curselection()
        if not selected:
            messagebox.showwarning("提示", "请先选择一个混合组")
            return
        text = self.script_list.get(selected[0])
        if "[混合组]" not in text:
            messagebox.showwarning("提示", "请选择混合组名称")
            return
        group_name = text.replace("▶ [混合组]", "").replace("▼ [混合组]", "").strip()
        
        try:
            group = self.mixed_group_manager.load_group(group_name)
        except Exception as e:
            messagebox.showerror("错误", f"加载混合组失败：{str(e)}")
            return
        
        steps = group.get("steps", [])
        notice = group.get("notice", "")
        
        # 复用创建对话框的代码，但预填数据
        # 为了简化，我们复制创建对话框并进行修改，这里直接调用一个通用编辑器
        # 由于代码较长，我们采用类似创建对话框的方式，但预先填充步骤
        # 以下为一个简化版本，利用之前定义的方法，可以重构，但这里提供完整代码
        # 为了保持回答简洁，我们提供一个可复用的编辑逻辑，但为了完整性，我们重新实现一个编辑对话框
        # （因为用户要求代码块，我们提供完整编辑方法）
        # 但这里我们简单处理：删除原组，重新创建（不推荐，因为会丢失ID），但为了演示，我们采用编辑式对话框。
        # 建议先删除原有组，然后以原名称保存新内容。
        # 这里我们实现一个和创建几乎相同的对话框，只是预填充数据。
        
        dialog = tk.Toplevel(self)
        dialog.title("编辑混合组")
        dialog.geometry("700x600")
        _center_window(dialog, self)
        dialog.transient(self)
        dialog.grab_set()
        self._set_window_icon(dialog)
        
        ttk.Label(dialog, text="混合组名称：").pack(pady=5)
        name_var = tk.StringVar(value=group_name)
        ttk.Entry(dialog, textvariable=name_var, width=40).pack(pady=5)
        
        ttk.Label(dialog, text="执行前提醒内容（组级别）：").pack(pady=5)
        notice_text = tk.Text(dialog, height=4, width=60)
        notice_text.insert(tk.END, notice)
        notice_text.pack(pady=5)
        
        step_frame = ttk.LabelFrame(dialog, text="步骤列表", padding=5)
        step_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=5)
        step_listbox = tk.Listbox(step_frame, selectmode=tk.SINGLE, font=('微软雅黑', 10))
        step_listbox.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        scroll = ttk.Scrollbar(step_frame, orient=tk.VERTICAL, command=step_listbox.yview)
        scroll.pack(side=tk.RIGHT, fill=tk.Y)
        step_listbox.config(yscrollcommand=scroll.set)
        
        # 复制步骤列表（深拷贝）
        import copy
        current_steps = copy.deepcopy(steps)
        
        def refresh_step_list():
            step_listbox.delete(0, tk.END)
            for idx, step in enumerate(current_steps, 1):
                stype = step.get("type")
                wait = step.get("wait_seconds", 0.0)
                auto = step.get("auto_continue", True)
                auto_str = "自动" if auto else "手动"
                if stype == "script":
                    desc = f"脚本: {step.get('name')}"
                elif stype == "script_group":
                    desc = f"脚本组: {step.get('name')}"
                elif stype == "screenshot_group":
                    desc = f"截图组: {step.get('name')}"
                elif stype == "screenshot_task":
                    desc = f"截图任务: {step.get('display', '任务')} (组:{step.get('group_name')})"
                else:
                    desc = f"步骤{idx}: 未知"
                step_listbox.insert(tk.END, f"{idx}. {desc} | 等待{wait}s | {auto_str}")
        
        # 这里我们采用重建方式（不推荐，但可行）：
        def confirm_edit():
            new_name = name_var.get().strip()
            if not new_name:
                messagebox.showerror("错误", "请输入组名")
                return
            if not current_steps:
                messagebox.showerror("错误", "至少保留一个步骤")
                return
            new_notice = notice_text.get("1.0", tk.END).strip()
            # 先删除旧组（如果名称改变，删除旧名）
            if new_name != group_name:
                self.mixed_group_manager.delete_group(group_name)
            # 保存新组
            self.mixed_group_manager.save_group(new_name, current_steps, new_notice)
            self.refresh_script_list()
            self.log_message(f"已更新混合组：{new_name}")
            dialog.destroy()
        
        # 添加步骤按钮（复用创建逻辑，此处只提供框架）
        # 我们提供几个按钮调用内部添加函数，这些函数与创建时相同，可复制。
        # 为简洁，我们假设读者已理解，可以参照创建对话框实现。
        # 但我们仍提供必要的代码：
        
        # 获取可用资源
        scripts = self.script_manager.list_scripts()
        script_groups = self.script_group_manager.list_groups()
        screenshot_groups = self.screenshot_engine.list_groups()
        
        def add_script_step():
            if not scripts:
                messagebox.showinfo("提示", "没有可用的普通脚本", parent=dialog)
                return
            script_name = self._select_from_list("选择脚本", scripts, parent=dialog)
            if script_name:
                current_steps.append({"type": "script", "name": script_name})
                refresh_step_list()
        
        def add_script_group_step():
            if not script_groups:
                messagebox.showinfo("提示", "没有可用的脚本组", parent=dialog)
                return
            group_name = self._select_from_list("选择脚本组", script_groups, parent=dialog)
            if group_name:
                current_steps.append({"type": "script_group", "name": group_name})
                refresh_step_list()
        
        def add_screenshot_group_step():
            if not screenshot_groups:
                messagebox.showinfo("提示", "没有可用的截图组", parent=dialog)
                return
            group_name = self._select_from_list("选择截图组", screenshot_groups, parent=dialog)
            if group_name:
                current_steps.append({"type": "screenshot_group", "name": group_name})
                refresh_step_list()
        
        def add_screenshot_task_step():
            if not screenshot_groups:
                messagebox.showinfo("提示", "没有可用的截图组", parent=dialog)
                return
            group_name = self._select_from_list("选择截图组", screenshot_groups, parent=dialog)
            if not group_name:
                return
            if not self.screenshot_engine.set_active_group(group_name):
                messagebox.showerror("错误", "无法切换到该组", parent=dialog)
                return
            tasks = self.screenshot_engine.tasks
            if not tasks:
                messagebox.showinfo("提示", "该截图组没有任务", parent=dialog)
                return
            task_display_list = [f"{i + 1}. {task.get('display_name', f'任务{i + 1}')}" for i, task in enumerate(tasks)]
            selected_display = self._select_from_list("选择截图任务", task_display_list, parent=dialog)
            if not selected_display:
                return
            try:
                idx = int(selected_display.split('.')[0]) - 1
                if idx < 0 or idx >= len(tasks):
                    raise ValueError
            except:
                messagebox.showerror("错误", "无效选择", parent=dialog)
                return
            task = tasks[idx]
            current_steps.append({
                "type":       "screenshot_task",
                "group_name": group_name,
                "task_index": idx,
                "display":    task.get('display_name', f'任务{idx + 1}')
            })
            refresh_step_list()
        
        btn_frame = ttk.Frame(dialog)
        btn_frame.pack(fill=tk.X, pady=5)
        
        ttk.Button(btn_frame, text="添加脚本", command=add_script_step).pack(side=tk.LEFT, padx=2)
        ttk.Button(btn_frame, text="添加脚本组", command=add_script_group_step).pack(side=tk.LEFT, padx=2)
        ttk.Button(btn_frame, text="添加截图组", command=add_screenshot_group_step).pack(side=tk.LEFT, padx=2)
        ttk.Button(btn_frame, text="添加截图任务", command=add_screenshot_task_step).pack(side=tk.LEFT, padx=2)
        
        def remove_step():
            sel = step_listbox.curselection()
            if not sel:
                return
            idx = sel[0]
            del current_steps[idx]
            refresh_step_list()
        
        def move_up():
            sel = step_listbox.curselection()
            if not sel or sel[0] == 0:
                return
            i = sel[0]
            current_steps[i - 1], current_steps[i] = current_steps[i], current_steps[i - 1]
            refresh_step_list()
            step_listbox.selection_set(i - 1)
        
        def move_down():
            sel = step_listbox.curselection()
            if not sel or sel[0] >= len(current_steps) - 1:
                return
            i = sel[0]
            current_steps[i + 1], current_steps[i] = current_steps[i], current_steps[i + 1]
            refresh_step_list()
            step_listbox.selection_set(i + 1)
        
        ttk.Button(btn_frame, text="移除步骤", command=remove_step).pack(side=tk.LEFT, padx=2)
        ttk.Button(btn_frame, text="上移", command=move_up).pack(side=tk.LEFT, padx=2)
        ttk.Button(btn_frame, text="下移", command=move_down).pack(side=tk.LEFT, padx=2)
        
        refresh_step_list()
        ttk.Button(dialog, text="保存修改", style="Primary.TButton", command=confirm_edit).pack(pady=10)
    
    def add_mixed_group_to_queue(self):
        """将选中的混合组加入队列"""
        selected = self.script_list.curselection()
        if not selected:
            messagebox.showwarning("提示", "请先选择一个混合组")
            return
        text = self.script_list.get(selected[0])
        if "[混合组]" not in text:
            messagebox.showwarning("提示", "请选择混合组名称")
            return
        group_name = text.replace("▶ [混合组]", "").replace("▼ [混合组]", "").strip()
        self.current_queue.append({
            "type": "mixed_group",
            "name": group_name
        })
        self.queue_list.insert(tk.END, f"[混合组] {group_name}")
        self.log_message(f"已添加混合组到队列：{group_name}")
    
    def delete_mixed_group(self):
        selected = self.script_list.curselection()
        if not selected:
            return
        text = self.script_list.get(selected[0])
        if "[混合组]" not in text:
            messagebox.showwarning("提示", "请先选择混合组")
            return
        group_name = text.replace("▶ [混合组]", "").replace("▼ [混合组]", "").strip()
        if messagebox.askyesno("确认删除", f"确定删除混合组：{group_name} 吗？"):
            self.mixed_group_manager.delete_group(group_name)
            self.expanded_groups.discard(group_name)
            self.refresh_script_list()
            self.log_message(f"已删除混合组：{group_name}")
    
    def _select_from_list(self, title, items, parent=None):
        """弹出一个列表选择对话框，返回用户选中的项，如果取消返回 None"""
        if not items:
            messagebox.showinfo("提示", "列表为空，没有可选项", parent=parent)
            return None
        if parent is None:
            parent = self
        
        dialog = tk.Toplevel(parent)
        dialog.title(title)
        dialog.geometry("400x300")
        dialog.transient(parent)
        dialog.grab_set()
        self._set_window_icon(dialog)
        
        # 列表
        listbox = tk.Listbox(dialog, selectmode=tk.SINGLE, font=('微软雅黑', 10))
        listbox.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
        for item in items:
            listbox.insert(tk.END, item)
        
        # 按钮
        btn_frame = ttk.Frame(dialog)
        btn_frame.pack(pady=5)
        result = [None]  # 用列表保存结果，以便在嵌套函数中修改
        
        def on_confirm():
            sel = listbox.curselection()
            if sel:
                result[0] = listbox.get(sel[0])
            dialog.destroy()
        
        def on_cancel():
            dialog.destroy()
        
        # 双击选择
        listbox.bind("<Double-Button-1>", lambda e: on_confirm())
        
        ttk.Button(btn_frame, text="确定", style="Primary.TButton", command=on_confirm).pack(side=tk.LEFT, padx=5)
        ttk.Button(btn_frame, text="取消", command=on_cancel).pack(side=tk.LEFT, padx=5)
        
        # 居中
        dialog.update_idletasks()
        w = dialog.winfo_width()
        h = dialog.winfo_height()
        x = (dialog.winfo_screenwidth() // 2) - (w // 2)
        y = (dialog.winfo_screenheight() // 2) - (h // 2)
        dialog.geometry(f"+{x}+{y}")
        
        parent.wait_window(dialog)
        return result[0]
    
    def add_screenshot_group_to_queue(self):
        """将当前选中的截图组加入执行队列"""
        group_name = self.screenshot_engine.active_group_name
        if not group_name:
            messagebox.showwarning("提示", "当前没有可用的截图组")
            return
        # 检查是否已存在相同截图组（可选，允许重复添加）
        self.current_queue.append({
            "type": "screenshot_group",
            "name": group_name
        })
        self.queue_list.insert(tk.END, f"[截图组] {group_name}")
        self.log_message(f"已添加截图组到队列：{group_name}")
    
    def add_single_screenshot_task_to_queue(self):
        """将当前选中的单个截图任务加入队列"""
        selected = self.screenshot_task_list.curselection()
        if not selected:
            messagebox.showwarning("提示", "请先选中一个截图任务")
            return
        index = selected[0]
        tasks = self.screenshot_engine.tasks
        if index < 0 or index >= len(tasks):
            messagebox.showerror("错误", "选中的任务无效")
            return
        task = tasks[index]
        # 获取当前组名
        group_name = self.screenshot_engine.active_group_name
        # 添加到队列
        self.current_queue.append({
            "type":       "screenshot_task",
            "group_name": group_name,
            "task_index": index,
            "display":    f"{task.get('display_name', f'任务{index + 1}')} (截图)"
        })
        self.queue_list.insert(tk.END, f"[截图任务] {task.get('display_name', f'任务{index + 1}')}")
        self.log_message(f"已添加单个截图任务到队列：{task.get('display_name', f'任务{index + 1}')}")
    
    def process_screenshot_task(self, item):
        """执行单个截图任务（队列项）"""
        self._signal_task_activity()
        group_name = item.get("group_name")
        task_index = item.get("task_index")
        if group_name is None or task_index is None:
            self.log_message("截图任务队列项缺少组名或索引")
            self.current_script_index += 1
            self.continue_or_finish()
            return
        
        self.log_message(f"执行单个截图任务：组 [{group_name}] 任务 {task_index + 1}")
        try:
            success = self.screenshot_engine.run_single_task(group_name, task_index)
            if success:
                self.log_message("截图任务执行完成")
            else:
                self.log_message("截图任务执行失败（可能未找到匹配）")
        except Exception as e:
            self.log_message(f"执行截图任务出错：{str(e)}")
        
        # 继续队列
        self.current_script_index += 1
        self.continue_or_finish()
    
    def _bind_wheel_tree(self, widget, handler):
        """给容器及其所有后代绑定鼠标滚轮处理，销毁中的控件自动跳过。"""
        try:
            widget.bind("<MouseWheel>", handler)
        except Exception:
            return
        try:
            children = widget.winfo_children()
        except Exception:
            return
        for ch in children:
            self._bind_wheel_tree(ch, handler)

    def _make_scrollable_frame(self, parent):
        """创建一个纵向可滚动容器，滚动条仅在内容超出可视高度时才出现。
        返回 (outer, inner)：把内容控件 pack 到 inner 里即可。
        outer._scroll_refresh() 可在窗口尺寸变化后手动刷新滚动条显隐。"""
        outer = ttk.Frame(parent)
        canvas = tk.Canvas(outer, highlightthickness=0, bd=0)
        vbar = ttk.Scrollbar(outer, orient=tk.VERTICAL, command=canvas.yview)
        inner = ttk.Frame(canvas)
        inner_win = canvas.create_window((0, 0), window=inner, anchor="nw")

        def refresh(event=None):
            try:
                canvas.itemconfigure(inner_win, width=canvas.winfo_width())
            except Exception:
                pass
            try:
                bbox = canvas.bbox("all")
                if not bbox:
                    return
                canvas.configure(scrollregion=bbox)
                content_h = bbox[3] - bbox[1]
                view_h = canvas.winfo_height()
                if content_h > view_h + 2:
                    if not vbar.winfo_ismapped():
                        vbar.pack(side=tk.RIGHT, fill=tk.Y)
                else:
                    if vbar.winfo_ismapped():
                        vbar.pack_forget()
            except Exception:
                pass

        inner.bind("<Configure>", refresh)
        canvas.bind("<Configure>", refresh)

        def on_wheel(event):
            if vbar.winfo_ismapped():
                try:
                    canvas.yview_scroll(int(-1 * (event.delta / 120)), "units")
                except Exception:
                    pass

        # 延迟绑定整棵控件树，确保子控件创建完成后滚轮也能滚动
        try:
            parent.after(120, lambda: self._bind_wheel_tree(inner, on_wheel))
        except Exception:
            pass
        canvas.bind("<MouseWheel>", on_wheel)
        canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        outer._scroll_refresh = refresh
        return outer, inner

    def _build_preview_photo(self, original, preview_size, master):
        """v1.10.4：生成截图预览对应的 ImageTk.PhotoImage，绝不让异常冒泡。

        打包（PyInstaller onefile）环境里 ImageTk.PhotoImage 可能因 Tk 版本/资源
        差异抛异常；v1.10.3 只保护了第一次调用，降级分支里的第二次调用一旦失败
        就会中断整个窗口构建，表现为「只有边框、内容全空」。这里把 resize 与
        PhotoImage 的每一步都逐级回退，最差返回 None，由调用方退化为文字提示，
        保证窗口一定能完整构建。显式传 master 也能修复未绑定默认 root 导致的
        TclError（打包环境下 PhotoImage 失败的常见根因）。
        """
        # 1) 缩放：逐级回退，任何一步成功即用
        preview = None
        for make in (
            lambda: original.resize(preview_size, Image.Resampling.LANCZOS),
            lambda: original.resize(preview_size),
            lambda: Image.new("RGB", preview_size, (238, 238, 238)),
        ):
            try:
                candidate = make()
                if candidate is not None:
                    preview = candidate
                    break
            except Exception:
                continue
        if preview is None:
            return None

        # 2) PhotoImage：显式绑定 master，先原图后纯色占位，全部失败返回 None
        for img in (preview, Image.new("RGB", preview_size, (238, 238, 238))):
            for use_master in (True, False):
                try:
                    photo = (ImageTk.PhotoImage(img, master=master) if use_master
                             else ImageTk.PhotoImage(img))
                    if photo is not None:
                        return photo
                except Exception:
                    continue
        return None

    def add_screenshot_task(self):
        # v1.10.6：若当前列表有选中的任务，新增项默认插到它的下一项，
        # 而不是一律追加到末尾；没有选中项时仍追加到末尾。
        insert_at = None
        try:
            selected = self.screenshot_task_list.curselection()
            if selected:
                insert_at = int(selected[0]) + 1
        except Exception:
            insert_at = None
        file_path = filedialog.askopenfilename(
            title="选择用户截图",
            filetypes=[("图片文件", "*.png;*.jpg;*.jpeg;*.bmp")]
        )
        if not file_path:
            return
        self.open_screenshot_task_editor(file_path=file_path, insert_at=insert_at)
    
    def edit_screenshot_task(self):
        selected = self.screenshot_task_list.curselection()
        if not selected:
            messagebox.showwarning("提示", "请先选择要编辑的截图任务")
            return
        index = selected[0]
        task = self.screenshot_engine.tasks[index]
        if task.get("type", "normal") == "branch":
            self.add_screenshot_branch_task(edit_index=index)
            return
        self.open_screenshot_task_editor(
            file_path=task["image_path"],
            task_index=index,
            task=task
        )

    def replace_screenshot_image(self):
        """更换选中任务的截图文件：普通任务直接换图；条件分支先选候选再换图。保留任务位置与全部设置。"""
        selected = self.screenshot_task_list.curselection()
        if not selected:
            messagebox.showwarning("提示", "请先选择要更换截图的任务")
            return
        index = selected[0]
        task = self.screenshot_engine.tasks[index]
        branch_index = None
        if task.get("type", "normal") == "branch":
            branches = task.get("branches", [])
            if not branches:
                messagebox.showwarning("提示", "该分支节点没有候选截图")
                return
            if len(branches) == 1:
                branch_index = 0
            else:
                names = "\n".join(
                    f"{i + 1}. {b.get('display_name', '截图')}" for i, b in enumerate(branches))
                answer = simpledialog.askstring(
                    "选择候选截图",
                    f"该分支有 {len(branches)} 个候选截图，请输入要更换的序号：\n{names}",
                    parent=self)
                if not answer:
                    return
                try:
                    branch_index = int(answer.strip()) - 1
                except ValueError:
                    branch_index = -1
                if not (0 <= branch_index < len(branches)):
                    messagebox.showwarning("提示", "序号无效，已取消更换", parent=self)
                    return
        file_path = filedialog.askopenfilename(
            title="选择新的截图",
            filetypes=[("图片文件", "*.png;*.jpg;*.jpeg;*.bmp")])
        if not file_path:
            return
        try:
            if branch_index is None:
                self.screenshot_engine.replace_task_image(index, file_path)
                self.log_message(f"已更换截图：{os.path.basename(file_path)}（保留任务位置与全部设置）")
            else:
                self.screenshot_engine.replace_branch_image(index, branch_index, file_path)
                self.log_message(f"已更换候选截图：{os.path.basename(file_path)}（保留锚点与偏移）")
            self.refresh_screenshot_task_list()
        except Exception as e:
            messagebox.showerror("更换失败", str(e), parent=self)
    
    def open_screenshot_task_editor(self, file_path, task_index=None, task=None, insert_at=None):
        try:
            original = Image.open(file_path).convert("RGB")
        except Exception as e:
            messagebox.showerror("错误", f"无法读取截图：{str(e)}")
            return
        
        dialog = tk.Toplevel(self)
        dialog.title("编辑截图操作" if task_index is not None else "添加截图操作")
        # v1.10.5：左右分区布局——左侧截图选点，右侧设置区（内容过多时按需滚动）
        try:
            screen_h = dialog.winfo_screenheight()
            screen_w = dialog.winfo_screenwidth()
        except Exception:
            screen_h, screen_w = 1080, 1920
        win_w = min(1200, max(940, int(screen_w * 0.82)))
        win_h = min(920, max(680, int(screen_h * 0.82)))
        dialog.geometry(f"{win_w}x{win_h}")
        _center_window(dialog, self)
        dialog.minsize(min(860, win_w), min(560, win_h))
        dialog.transient(self)
        dialog.grab_set()

        try:
            self._set_window_icon(dialog)
        except Exception:
            pass

        # 顶部：说明文字（简短即可，细节在右侧各区里）
        ttk.Label(
            dialog,
            text="左侧截图选基准点：红色十字为基准点，蓝色十字为加入 X/Y 偏移后的最终操作点（可位于截图周边）。",
            wraplength=win_w - 40
        ).pack(pady=(8, 4))

        # 中间主体：左右分区
        body = ttk.Frame(dialog)
        body.pack(fill=tk.BOTH, expand=True, padx=8, pady=2)

        left_pane = ttk.Frame(body)
        left_pane.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=(0, 4))

        # 右侧设置区放进可滚动容器（滚动条仅在内容超出时显示）
        right_outer, right_inner = self._make_scrollable_frame(body)
        right_outer.pack(side=tk.RIGHT, fill=tk.BOTH, expand=True, padx=(4, 0))

        # 底部按钮区最后占位，始终可见
        btns = ttk.Frame(dialog)
        btns.pack(side=tk.BOTTOM, fill=tk.X, pady=8)

        preview_frame = ttk.LabelFrame(left_pane, text="截图内选点", padding=8)
        preview_frame.pack(fill=tk.BOTH, expand=True)
        
        max_w, max_h = 560, 520
        scale = min(max_w / original.width, max_h / original.height, 1.0)
        preview_size = (max(1, int(original.width * scale)), max(1, int(original.height * scale)))
        # v1.10.4：改用统一降级方法，任何一步失败都不会中断窗口构建。
        # 最差预览图为 None，canvas 里画文字提示，后面控件照常显示。
        preview_photo = self._build_preview_photo(original, preview_size, dialog)

        preview_margin = 90
        image_origin_x = preview_margin
        image_origin_y = preview_margin
        canvas_width = preview_size[0] + preview_margin * 2
        canvas_height = preview_size[1] + preview_margin * 2
        canvas = tk.Canvas(
            preview_frame,
            width=canvas_width,
            height=canvas_height,
            bg="#eeeeee",
            highlightthickness=1,
            highlightbackground="#888"
        )
        canvas.pack(expand=True)
        canvas.create_rectangle(
            image_origin_x - 1, image_origin_y - 1,
            image_origin_x + preview_size[0] + 1, image_origin_y + preview_size[1] + 1,
            outline="#666", width=1
        )
        if preview_photo is not None:
            canvas.create_image(image_origin_x, image_origin_y, anchor=tk.NW, image=preview_photo)
            canvas.image = preview_photo  # 保持引用，防止被 GC 回收导致图像消失
        else:
            canvas.create_text(
                canvas_width // 2, canvas_height // 2,
                text="预览图加载失败，但窗口功能仍可正常使用。\n请在下方「X / Y 微调」中直接输入坐标。",
                fill="#666", justify=tk.CENTER
            )
        
        default_x = original.width // 2
        default_y = original.height // 2
        anchor_x_var = tk.IntVar(
            value=int((task or {}).get("anchor_x") if (task or {}).get("anchor_x") is not None else default_x))
        anchor_y_var = tk.IntVar(
            value=int((task or {}).get("anchor_y") if (task or {}).get("anchor_y") is not None else default_y))
        offset_x_var = tk.IntVar(value=int((task or {}).get("offset_x", 0)))
        offset_y_var = tk.IntVar(value=int((task or {}).get("offset_y", 0)))
        point_status_var = tk.StringVar()
        marker_ids = []
        
        def redraw_marker(*_args):
            for item_id in marker_ids:
                canvas.delete(item_id)
            marker_ids.clear()
            
            base_x = image_origin_x + anchor_x_var.get() * scale
            base_y = image_origin_y + anchor_y_var.get() * scale
            final_source_x = anchor_x_var.get() + offset_x_var.get()
            final_source_y = anchor_y_var.get() + offset_y_var.get()
            final_x = image_origin_x + final_source_x * scale
            final_y = image_origin_y + final_source_y * scale
            
            marker_ids.extend([
                canvas.create_line(base_x - 10, base_y, base_x + 10, base_y, fill="red", width=2),
                canvas.create_line(base_x, base_y - 10, base_x, base_y + 10, fill="red", width=2),
                canvas.create_oval(base_x - 4, base_y - 4, base_x + 4, base_y + 4, outline="red", width=2),
                canvas.create_line(base_x, base_y, final_x, final_y, fill="#2468d4", width=2, dash=(4, 3)),
                canvas.create_line(final_x - 12, final_y, final_x + 12, final_y, fill="#0057d9", width=3),
                canvas.create_line(final_x, final_y - 12, final_x, final_y + 12, fill="#0057d9", width=3),
                canvas.create_oval(final_x - 5, final_y - 5, final_x + 5, final_y + 5, outline="#0057d9", width=2),
                canvas.create_text(final_x + 8, final_y - 10, anchor="sw", text="最终操作点", fill="#0057d9")
            ])
            inside = 0 <= final_source_x < original.width and 0 <= final_source_y < original.height
            location_text = "截图内部" if inside else "截图外部/周边"
            point_status_var.set(
                f"截图尺寸：{original.width}×{original.height}；基准点：({anchor_x_var.get()}, {anchor_y_var.get()})；"
                f"最终点：({final_source_x}, {final_source_y})，位于{location_text}"
            )
        
        def choose_point(event):
            local_x = event.x - image_origin_x
            local_y = event.y - image_origin_y
            if not (0 <= local_x < preview_size[0] and 0 <= local_y < preview_size[1]):
                return
            x = max(0, min(original.width - 1, int(round(local_x / scale))))
            y = max(0, min(original.height - 1, int(round(local_y / scale))))
            anchor_x_var.set(x)
            anchor_y_var.set(y)
            redraw_marker()
        
        canvas.bind("<Button-1>", choose_point)
        redraw_marker()
        ttk.Label(preview_frame, textvariable=point_status_var).pack(pady=(5, 0))
        
        settings = ttk.LabelFrame(right_inner, text="操作设置", padding=8)
        settings.pack(fill=tk.X, padx=2, pady=(2, 6))
        
        row1 = ttk.Frame(settings)
        row1.pack(fill=tk.X, pady=4)
        ttk.Label(row1, text="识别后操作：", width=12).pack(side=tk.LEFT)
        action_var = tk.StringVar(value=(task or {}).get("action", "左键单击"))
        action_combo = ttk.Combobox(
            row1,
            textvariable=action_var,
            state="readonly",
            width=18,
            values=SCREENSHOT_ACTIONS
        )
        action_combo.pack(side=tk.LEFT, padx=5)
        ttk.Label(row1, text="（鼠标操作或键盘操作）", foreground="gray").pack(side=tk.LEFT)

        row_scroll = ttk.Frame(settings)
        row_scroll.pack(fill=tk.X, pady=3)
        ttk.Label(row_scroll, text="滚动格数：", width=12).pack(side=tk.LEFT)
        scroll_notches_var = tk.IntVar(value=int((task or {}).get("scroll_notches", 5) or 5))
        ttk.Spinbox(row_scroll, from_=1, to=50, textvariable=scroll_notches_var,
                    width=8).pack(side=tk.LEFT, padx=5)
        ttk.Label(row_scroll, text="格（仅滚轮上/下滚时用，1 格≈3 行）",
                  foreground="gray", wraplength=240, justify=tk.LEFT).pack(side=tk.LEFT)
        adaptive_scroll_var = tk.BooleanVar(value=bool((task or {}).get("adaptive_scroll", False)))
        ttk.Checkbutton(settings, text="未命中时自动加滚（空滚一轮多滚 1 格，命中后恢复）",
                        variable=adaptive_scroll_var).pack(anchor=tk.W, pady=(2, 0))

        row_hits = ttk.Frame(settings)
        row_hits.pack(fill=tk.X, pady=3)
        ttk.Label(row_hits, text="命中目标：", width=12).pack(side=tk.LEFT)
        stop_after_hits_var = tk.IntVar(value=int((task or {}).get("stop_after_hits", 0) or 0))
        ttk.Spinbox(row_hits, from_=0, to=9999, textvariable=stop_after_hits_var,
                    width=8).pack(side=tk.LEFT, padx=5)
        ttk.Label(row_hits, text="次后停止流程（0=不限，适合点赞“点够 N 个就停”）",
                  foreground="gray", wraplength=300, justify=tk.LEFT).pack(side=tk.LEFT)

        row_verify = ttk.Frame(settings)
        row_verify.pack(fill=tk.X, pady=3)
        verify_click_var = tk.BooleanVar(value=bool((task or {}).get("verify_click", False)))
        ttk.Checkbutton(row_verify, text="点击后校验（点 1 秒后复查，目标未消失则不计次、不再重复点）",
                        variable=verify_click_var).pack(anchor=tk.W)
        ttk.Label(row_verify, text="适合目标被悬浮栏/弹窗遮挡的场景，防止空耗命中目标",
                  foreground="gray", wraplength=430, justify=tk.LEFT).pack(anchor=tk.W, pady=(2, 0))

        row2 = ttk.Frame(settings)
        row2.pack(fill=tk.X, pady=4)
        ttk.Label(row2, text="X 微调：", width=12).pack(side=tk.LEFT)
        ttk.Spinbox(row2, from_=-5000, to=5000, textvariable=offset_x_var, width=10).pack(side=tk.LEFT, padx=5)
        ttk.Label(row2, text="Y 微调：").pack(side=tk.LEFT, padx=(18, 0))
        ttk.Spinbox(row2, from_=-5000, to=5000, textvariable=offset_y_var, width=10).pack(side=tk.LEFT, padx=5)
        offset_x_var.trace_add("write", redraw_marker)
        offset_y_var.trace_add("write", redraw_marker)
        
        row3 = ttk.Frame(settings)
        row3.pack(fill=tk.X, pady=4)
        threshold_var = tk.DoubleVar(value=float((task or {}).get("threshold", 0.75)))
        ttk.Label(row3, text="匹配阈值：", width=12).pack(side=tk.LEFT)
        ttk.Spinbox(row3, from_=0.01, to=1.0, increment=0.01, textvariable=threshold_var, width=10).pack(side=tk.LEFT,
                                                                                                         padx=5)
        ttk.Label(row3, text="建议 0.70～0.90，越高越严格").pack(side=tk.LEFT, padx=10)
        
        row4 = ttk.Frame(settings)
        row4.pack(fill=tk.X, pady=4)
        wait_seconds_var = tk.DoubleVar(value=float((task or {}).get("wait_seconds", 0.0)))
        repeat_count_var = tk.IntVar(value=int((task or {}).get("repeat_count", 1)))
        ttk.Label(row4, text="识别后等待：", width=12).pack(side=tk.LEFT)
        ttk.Spinbox(row4, from_=0, to=86400, increment=0.1, textvariable=wait_seconds_var, width=10).pack(side=tk.LEFT,
                                                                                                          padx=5)
        ttk.Label(row4, text="秒").pack(side=tk.LEFT)
        ttk.Label(row4, text="重复操作：").pack(side=tk.LEFT, padx=(22, 0))
        ttk.Spinbox(row4, from_=1, to=999999, textvariable=repeat_count_var, width=10).pack(side=tk.LEFT, padx=5)
        ttk.Label(row4, text="次").pack(side=tk.LEFT)
        
        # ---- 键盘操作设置 ----
        kb_frame = ttk.LabelFrame(right_inner, text="键盘操作（识别成功后回放的键盘动作）", padding=8)
        kb_frame.pack(fill=tk.X, padx=2, pady=(2, 6))
        
        key_combo_var = tk.StringVar(value=str((task or {}).get("key_combo", "enter") or ""))
        key_text_var = tk.StringVar(value=str((task or {}).get("key_text", "") or ""))
        key_enter_var = tk.BooleanVar(value=bool((task or {}).get("key_enter_after", False)))
        
        kb_row1 = ttk.Frame(kb_frame)
        kb_row1.pack(fill=tk.X, pady=3)
        ttk.Label(kb_row1, text="按键组合：", width=12).pack(side=tk.LEFT)
        key_combo = ttk.Combobox(
            kb_row1, textvariable=key_combo_var, width=24, state="normal",
            values=[
                "enter", "tab", "esc", "space", "backspace", "delete",
                "up", "down", "left", "right", "f5",
                "ctrl+a", "ctrl+c", "ctrl+v", "ctrl+s", "ctrl+z", "alt+f4",
                "ctrl+shift+esc", "tab, tab, enter",
            ]
        )
        key_combo.pack(side=tk.LEFT, padx=5)
        ttk.Label(kb_row1, text="用 + 连接组合键，逗号分隔多个动作（如 tab, enter）",
                  foreground="gray", wraplength=200, justify=tk.LEFT).pack(side=tk.LEFT, padx=5)
        
        kb_row2 = ttk.Frame(kb_frame)
        kb_row2.pack(fill=tk.X, pady=3)
        ttk.Label(kb_row2, text="输入文本：", width=12).pack(side=tk.LEFT)
        ttk.Entry(kb_row2, textvariable=key_text_var, width=40).pack(side=tk.LEFT, padx=5)
        ttk.Checkbutton(kb_row2, text="输入后按回车", variable=key_enter_var).pack(side=tk.LEFT, padx=8)
        
        ttk.Label(kb_frame,
                  text="操作选择“键盘按键”时回放按键组合（支持 enter、tab、esc、方向键、F1~F12、ctrl/alt/shift/win 组合）；"
                       "选择“输入文本”时输入上面的文字（支持中文，≤300 字）。",
                  foreground="gray", wraplength=430, justify=tk.LEFT).pack(anchor=tk.W, pady=(2, 0))
        
        def confirm():
            try:
                threshold = float(threshold_var.get())
                if not 0.01 <= threshold <= 1.0:
                    raise ValueError("匹配阈值必须在 0.01～1.00 之间")
                wait_seconds = float(wait_seconds_var.get())
                repeat_count = int(repeat_count_var.get())
                if wait_seconds < 0:
                    raise ValueError("等待时间不能小于 0 秒")
                if repeat_count < 1:
                    raise ValueError("重复操作次数至少为 1 次")
                action = action_var.get()
                key_combo = key_combo_var.get().strip()
                key_text = key_text_var.get()
                if action == KEY_ACTION:
                    if not parse_key_sequence(key_combo):
                        raise ValueError(
                            "按键组合无法识别，请检查写法，例如：enter、ctrl+s、alt+f4、tab, enter")
                if action == TEXT_ACTION and not key_text:
                    raise ValueError("选择了“输入文本”，请输入要输入的文字")
                if len(key_text) > 300:
                    raise ValueError("输入文本过长（最多 300 字）")
                if task_index is None:
                    new_index = self.screenshot_engine.add_task(
                        image_path=file_path,
                        anchor_x=anchor_x_var.get(),
                        anchor_y=anchor_y_var.get(),
                        offset_x=offset_x_var.get(),
                        offset_y=offset_y_var.get(),
                        threshold=threshold,
                        action=action,
                        wait_seconds=wait_seconds,
                        repeat_count=repeat_count,
                        key_combo=key_combo,
                        key_text=key_text,
                        key_enter_after=bool(key_enter_var.get()),
                        scroll_notches=int(scroll_notches_var.get()),
                        stop_after_hits=int(stop_after_hits_var.get()),
                        adaptive_scroll=bool(adaptive_scroll_var.get()),
                        verify_click=bool(verify_click_var.get()),
                        insert_at=insert_at
                    )
                    self.log_message(f"已添加截图任务：{os.path.basename(file_path)} / {action}")
                else:
                    self.screenshot_engine.update_task(
                        task_index,
                        anchor_x=anchor_x_var.get(),
                        anchor_y=anchor_y_var.get(),
                        offset_x=offset_x_var.get(),
                        offset_y=offset_y_var.get(),
                        threshold=threshold,
                        action=action,
                        wait_seconds=wait_seconds,
                        repeat_count=repeat_count,
                        key_combo=key_combo,
                        key_text=key_text,
                        key_enter_after=bool(key_enter_var.get()),
                        scroll_notches=int(scroll_notches_var.get()),
                        stop_after_hits=int(stop_after_hits_var.get()),
                        adaptive_scroll=bool(adaptive_scroll_var.get()),
                        verify_click=bool(verify_click_var.get())
                    )
                    self.log_message(f"已更新截图任务：{task.get('display_name', os.path.basename(file_path))}")
                self.refresh_screenshot_task_list()
                # v1.10.6：新增时选中刚插入的位置（含插到选中项下方的情况）；
                # 编辑时仍选中被编辑项。并滚动到可见，方便连续在中间插入。
                final_index = new_index if task_index is None else task_index
                if final_index is not None and final_index < self.screenshot_task_list.size():
                    self.screenshot_task_list.selection_clear(0, tk.END)
                    self.screenshot_task_list.selection_set(final_index)
                    self.screenshot_task_list.see(final_index)
                dialog.destroy()
            except Exception as e:
                messagebox.showerror("设置错误", str(e), parent=dialog)
        
        ttk.Button(btns, text="保存设置", command=confirm).pack(side=tk.LEFT, padx=10, pady=4)
        ttk.Button(btns, text="取消", command=dialog.destroy).pack(side=tk.LEFT, padx=5, pady=4)
        # v1.10.3：grab_set 后强制刷新一次布局，避免部分环境窗口内容渲染滞后显示空白
        try:
            dialog.update_idletasks()
        except Exception:
            pass
    
    def refresh_screenshot_group_controls(self):
        """任何改变「当前组」的操作后，下拉框和本组循环数值必须一起刷新。"""
        if not hasattr(self, "screenshot_group_combo"):
            return
        names = self.screenshot_engine.list_groups()
        self.screenshot_group_combo["values"] = names
        name = self.screenshot_engine.active_group_name
        self.screenshot_group_var.set(name)
        self._load_group_loop(name)
    
    def on_screenshot_group_changed(self, event=None):
        name = self.screenshot_group_var.get().strip()
        # 切换前把输入框里的数字存回「它原来所属的组」。
        # 注意此刻下拉框已经是新组名，不能用下拉框的值来判断要保存到哪一组。
        self._commit_loop_var()
        if self.screenshot_engine.set_active_group(name):
            self.refresh_screenshot_group_controls()
            self.refresh_screenshot_task_list()
            self.update_screenshot_mode_status(f"当前组：{name}")
    
    def add_screenshot_group(self):
        name = simpledialog.askstring("新增截图组", "请输入组名：", parent=self)
        if not name:
            return
        try:
            self.screenshot_engine.add_group(name)
            self.refresh_screenshot_group_controls()
            self.refresh_screenshot_task_list()
            self.log_message(f"已新增截图组：{name}")
        except Exception as e:
            messagebox.showerror("新增失败", str(e), parent=self)
    
    def rename_screenshot_group(self):
        old = self.screenshot_engine.active_group_name
        name = simpledialog.askstring("重命名截图组", "请输入新组名：", initialvalue=old, parent=self)
        if not name or name == old:
            return
        try:
            self.screenshot_engine.rename_group(old, name)
            self.refresh_screenshot_group_controls()
            self.log_message(f"截图组已重命名：{old} → {name}")
        except Exception as e:
            messagebox.showerror("重命名失败", str(e), parent=self)
    
    def duplicate_screenshot_group(self):
        source = self.screenshot_engine.active_group_name
        name = simpledialog.askstring("复制截图组", "请输入新组名：", initialvalue=f"{source}-副本", parent=self)
        if not name:
            return
        try:
            self.screenshot_engine.duplicate_group(source, name)
            self.refresh_screenshot_group_controls()
            self.refresh_screenshot_task_list()
            self.log_message(f"已复制截图组：{source} → {name}")
        except Exception as e:
            messagebox.showerror("复制失败", str(e), parent=self)
    
    def delete_screenshot_group(self):
        name = self.screenshot_engine.active_group_name
        if not messagebox.askyesno("删除截图组", f"确定删除截图组“{name}”及其中全部任务吗？", parent=self):
            return
        try:
            self.screenshot_engine.remove_group(name)
            self.refresh_screenshot_group_controls()
            self.refresh_screenshot_task_list()
            self.log_message(f"已删除截图组：{name}")
        except Exception as e:
            messagebox.showerror("删除失败", str(e), parent=self)
    
    def add_screenshot_branch_task(self, edit_index=None):
        """添加条件分支（增强版：可逐个设置每张截图的锚点与偏移，并支持超时跳过）。
        edit_index 不为空时进入编辑模式：就地修改该分支节点，保留任务位置。"""
        existing = None
        if edit_index is not None:
            try:
                existing = self.screenshot_engine.tasks[edit_index]
            except IndexError:
                existing = None
            if existing is None or existing.get("type", "normal") != "branch":
                messagebox.showwarning("提示", "目标位置不是条件分支节点")
                return
        dialog = tk.Toplevel(self)
        dialog.title("编辑条件分支 - 修改候选截图" if existing is not None else "添加条件分支 - 编辑候选截图")
        try:
            screen_h = dialog.winfo_screenheight()
            screen_w = dialog.winfo_screenwidth()
        except Exception:
            screen_h, screen_w = 1080, 1920
        dialog.geometry(f"{min(1200, max(800, screen_w - 80))}x{min(750, max(600, screen_h - 140))}")
        _center_window(dialog, self)
        dialog.minsize(800, 560)
        dialog.transient(self)
        dialog.grab_set()
        try:
            self._set_window_icon(dialog)
        except:
            pass
        
        # 底部按钮先占位，保证按钮始终可见
        btn_frame = ttk.Frame(dialog)
        btn_frame.pack(side=tk.BOTTOM, fill=tk.X, pady=8)
        
        branch_items = []

        # 全局参数
        global_threshold = tk.DoubleVar(value=0.75)
        global_action = tk.StringVar(value="左键单击")
        global_wait = tk.DoubleVar(value=0.0)
        global_timeout = tk.DoubleVar(value=0.0)  # 新增：分支超时

        # 编辑模式：用现有节点预填
        if existing is not None:
            branches0 = existing.get("branches", [])
            ref = branches0[0] if branches0 else {}
            global_threshold.set(float(ref.get("threshold", 0.75)))
            global_action.set(ref.get("action", "左键单击"))
            global_wait.set(float(ref.get("wait_seconds", 0.0)))
            global_timeout.set(float(existing.get("branch_timeout", 0.0)))
            branch_items = [dict(b) for b in branches0]
        
        # ---- 左侧：列表 ----
        left_frame = ttk.LabelFrame(dialog, text="候选截图列表", padding=5)
        left_frame.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=5, pady=5)
        
        listbox = tk.Listbox(left_frame, selectmode=tk.SINGLE, font=('微软雅黑', 10))
        listbox.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        
        list_scroll = ttk.Scrollbar(left_frame, orient=tk.VERTICAL, command=listbox.yview)
        list_scroll.pack(side=tk.RIGHT, fill=tk.Y)
        listbox.config(yscrollcommand=list_scroll.set)
        
        list_btn_frame = ttk.Frame(left_frame)
        list_btn_frame.pack(fill=tk.X, pady=5)
        
        def refresh_list():
            listbox.delete(0, tk.END)
            for idx, item in enumerate(branch_items, start=1):
                name = os.path.basename(item.get('image_path', ''))
                anchor = (item.get('anchor_x', '?'), item.get('anchor_y', '?'))
                offset = (item.get('offset_x', 0), item.get('offset_y', 0))
                listbox.insert(tk.END, f"{idx}. {name}  基准{anchor}  偏移{offset}")
        
        def add_branch_item():
            file_path = filedialog.askopenfilename(
                title="选择候选截图",
                filetypes=[("图片文件", "*.png;*.jpg;*.jpeg;*.bmp")]
            )
            if not file_path:
                return
            settings = self._open_single_branch_editor(file_path)
            if settings is None:
                return
            branch_items.append(settings)
            refresh_list()
        
        def remove_branch_item():
            sel = listbox.curselection()
            if not sel:
                return
            index = sel[0]
            del branch_items[index]
            refresh_list()
        
        def edit_branch_item():
            sel = listbox.curselection()
            if not sel:
                return
            index = sel[0]
            current = branch_items[index]
            new_settings = self._open_single_branch_editor(current['image_path'], current)
            if new_settings is not None:
                # 保留原有附加信息（display_name 等），仅更新锚点与偏移
                merged = dict(current)
                merged.update(new_settings)
                branch_items[index] = merged
                refresh_list()

        def replace_branch_item_image():
            sel = listbox.curselection()
            if not sel:
                return
            index = sel[0]
            file_path = filedialog.askopenfilename(
                title="选择新的候选截图（保留锚点与偏移）",
                filetypes=[("图片文件", "*.png;*.jpg;*.jpeg;*.bmp")]
            )
            if not file_path:
                return
            current = dict(branch_items[index])
            current['image_path'] = file_path
            branch_items[index] = current
            refresh_list()
        
        def move_up():
            sel = listbox.curselection()
            if not sel or sel[0] == 0:
                return
            i = sel[0]
            branch_items[i - 1], branch_items[i] = branch_items[i], branch_items[i - 1]
            refresh_list()
            listbox.selection_set(i - 1)
        
        def move_down():
            sel = listbox.curselection()
            if not sel or sel[0] >= len(branch_items) - 1:
                return
            i = sel[0]
            branch_items[i + 1], branch_items[i] = branch_items[i], branch_items[i + 1]
            refresh_list()
            listbox.selection_set(i + 1)
        
        ttk.Button(list_btn_frame, text="添加截图", command=add_branch_item).pack(side=tk.LEFT, padx=2)
        ttk.Button(list_btn_frame, text="编辑", command=edit_branch_item).pack(side=tk.LEFT, padx=2)
        ttk.Button(list_btn_frame, text="换图", command=replace_branch_item_image).pack(side=tk.LEFT, padx=2)
        ttk.Button(list_btn_frame, text="删除", command=remove_branch_item).pack(side=tk.LEFT, padx=2)
        ttk.Button(list_btn_frame, text="上移", command=move_up).pack(side=tk.LEFT, padx=2)
        ttk.Button(list_btn_frame, text="下移", command=move_down).pack(side=tk.LEFT, padx=2)
        
        # ---- 右侧：全局设置 ----
        right_frame = ttk.LabelFrame(dialog, text="全局设置（应用于所有分支）", padding=10)
        right_frame.pack(side=tk.RIGHT, fill=tk.BOTH, expand=True, padx=5, pady=5)
        
        ttk.Label(right_frame, text="匹配阈值：").grid(row=0, column=0, sticky='e', pady=5)
        ttk.Spinbox(right_frame, from_=0.01, to=1.0, increment=0.01,
                    textvariable=global_threshold, width=12).grid(row=0, column=1, sticky='w')
        
        ttk.Label(right_frame, text="识别后等待(秒)：").grid(row=1, column=0, sticky='e', pady=5)
        ttk.Spinbox(right_frame, from_=0, to=86400, increment=0.1,
                    textvariable=global_wait, width=12).grid(row=1, column=1, sticky='w')
        
        ttk.Label(right_frame, text="识别后操作：").grid(row=2, column=0, sticky='e', pady=5)
        ttk.Combobox(right_frame, textvariable=global_action, state='readonly', width=16,
                     values=SCREENSHOT_ACTIONS).grid(row=2, column=1, sticky='w')
        
        # 键盘操作（全局）
        global_key_combo = tk.StringVar(value=(ref.get("key_combo") or "enter") if existing else "enter")
        global_key_text = tk.StringVar(value=str(ref.get("key_text", "")) if existing else "")
        global_key_enter = tk.BooleanVar(value=bool(ref.get("key_enter_after", False)) if existing else False)
        
        ttk.Label(right_frame, text="按键组合：").grid(row=3, column=0, sticky='e', pady=5)
        ttk.Combobox(right_frame, textvariable=global_key_combo, width=20, state='normal',
                     values=["enter", "tab", "esc", "space", "backspace", "delete",
                             "up", "down", "left", "right", "f5",
                             "ctrl+a", "ctrl+c", "ctrl+v", "ctrl+s", "ctrl+z", "alt+f4",
                             "tab, tab, enter"]).grid(row=3, column=1, sticky='w')
        
        ttk.Label(right_frame, text="输入文本：").grid(row=4, column=0, sticky='e', pady=5)
        ttk.Entry(right_frame, textvariable=global_key_text, width=26).grid(row=4, column=1, sticky='w', pady=5)
        
        ttk.Checkbutton(right_frame, text="输入后按回车", variable=global_key_enter).grid(
            row=5, column=0, columnspan=2, sticky='w', pady=(0, 5))
        
        ttk.Label(right_frame, text="分支等待超时(秒)：").grid(row=6, column=0, sticky='e', pady=5)
        ttk.Spinbox(right_frame, from_=0, to=86400, increment=0.5,
                    textvariable=global_timeout, width=12).grid(row=6, column=1, sticky='w')

        global_scroll_notches = tk.IntVar(value=int(ref.get("scroll_notches", 5) or 5) if existing else 5)
        ttk.Label(right_frame, text="滚动格数：").grid(row=7, column=0, sticky='e', pady=5)
        ttk.Spinbox(right_frame, from_=1, to=50, textvariable=global_scroll_notches,
                    width=12).grid(row=7, column=1, sticky='w')

        global_stop_after_hits = tk.IntVar(
            value=max((int(b.get("stop_after_hits", 0) or 0) for b in branch_items), default=0) if existing else 0)
        ttk.Label(right_frame, text="命中目标：").grid(row=8, column=0, sticky='e', pady=5)
        ttk.Spinbox(right_frame, from_=0, to=9999, textvariable=global_stop_after_hits,
                    width=12).grid(row=8, column=1, sticky='w')
        ttk.Label(right_frame, text="次（0=不限）", foreground="gray").grid(
            row=8, column=2, sticky='w', padx=(4, 0))

        global_repeat_until_miss = tk.BooleanVar(value=bool(existing.get("repeat_until_miss", False)) if existing else False)
        ttk.Checkbutton(right_frame, text="命中后连续执行（点完当前画面上所有可见目标，直到超时未命中才进入下一任务）",
                        variable=global_repeat_until_miss).grid(
            row=9, column=0, columnspan=3, sticky='w', pady=(0, 5))

        global_verify_click = tk.BooleanVar(value=bool(existing.get("verify_click", False)) if existing else False)
        ttk.Checkbutton(right_frame, text="点击后校验（点击 1 秒后复查，目标未消失则不计次数、该位置不再重复点击，防悬浮栏遮挡）",
                        variable=global_verify_click).grid(
            row=10, column=0, columnspan=3, sticky='w', pady=(0, 5))

        ttk.Label(right_frame,
                  text="操作选择“键盘按键”时回放按键组合；选择“输入文本”时输入上面的文字；\n"
                       "“滚轮上滚/下滚”按上面的格数滚动（滚轮事件作用于鼠标所在位置，会先移到屏幕中央）。\n"
                       "0 = 无限等待直到某个分支出现；\n大于0 = 超时后自动跳过该分支节点，继续主线下一个任务；\n"
                       "命中目标 = 该分支累计成功执行 N 次后，整个截图流程自动停止（配合“整组循环”填大值使用）。",
                  foreground="gray", justify=tk.LEFT).grid(row=11, column=0, columnspan=2, pady=8, sticky='w')

        ttk.Label(right_frame, text="提示：双击列表项可编辑该分支的锚点与偏移",
                  foreground="gray").grid(row=12, column=0, columnspan=2, pady=8)
        
        listbox.bind("<Double-Button-1>", lambda e: edit_branch_item())
        
        # ---- 底部按钮（btn_frame 已提前创建并占位） ----
        def confirm():
            if not branch_items:
                messagebox.showerror("错误", "请至少添加一个候选截图", parent=dialog)
                return
            action = global_action.get()
            key_combo = global_key_combo.get().strip()
            key_text = global_key_text.get()
            if action == KEY_ACTION and not parse_key_sequence(key_combo):
                messagebox.showerror("错误", "按键组合无法识别，请检查写法，例如：enter、ctrl+s、tab, enter",
                                     parent=dialog)
                return
            if action == TEXT_ACTION and not key_text:
                messagebox.showerror("错误", "选择了“输入文本”，请输入要输入的文字", parent=dialog)
                return
            try:
                if existing is not None:
                    self.screenshot_engine.update_branch_task(
                        edit_index,
                        branches_details=branch_items,
                        threshold=global_threshold.get(),
                        action=action,
                        wait_seconds=global_wait.get(),
                        branch_timeout=global_timeout.get(),
                        key_combo=key_combo,
                        key_text=key_text,
                        key_enter_after=bool(global_key_enter.get()),
                        scroll_notches=int(global_scroll_notches.get()),
                        stop_after_hits=int(global_stop_after_hits.get()),
                        repeat_until_miss=bool(global_repeat_until_miss.get()),
                        verify_click=bool(global_verify_click.get())
                    )
                    self.refresh_screenshot_task_list()
                    self.log_message(
                        f"已更新条件分支：{len(branch_items)} 个候选截图（保留原任务位置）")
                    dialog.destroy()
                    return
                self.screenshot_engine.add_branch_task_detailed(
                    branches_details=branch_items,
                    threshold=global_threshold.get(),
                    action=action,
                    wait_seconds=global_wait.get(),
                    branch_timeout=global_timeout.get(),
                    key_combo=key_combo,
                    key_text=key_text,
                    key_enter_after=bool(global_key_enter.get()),
                    scroll_notches=int(global_scroll_notches.get()),
                    stop_after_hits=int(global_stop_after_hits.get()),
                    repeat_until_miss=bool(global_repeat_until_miss.get()),
                        verify_click=bool(global_verify_click.get())
                )
                self.refresh_screenshot_task_list()
                timeout_text = f"{global_timeout.get():.1f}s" if global_timeout.get() > 0 else "无限等待"
                self.log_message(
                    f"已添加条件分支：{len(branch_items)} 个候选截图，超时设置：{timeout_text}")
                dialog.destroy()
            except Exception as e:
                messagebox.showerror("添加失败", str(e), parent=dialog)
        
        ttk.Button(btn_frame, text="保存修改" if existing is not None else "保存分支",
                   style="Primary.TButton", command=confirm).pack(side=tk.LEFT, padx=5)
        ttk.Button(btn_frame, text="取消", command=dialog.destroy).pack(side=tk.LEFT, padx=5)
        
        refresh_list()
    
    def _open_single_branch_editor(self, file_path, current=None):
        """
        为单个分支截图打开设置编辑器（仅锚点、偏移），返回字典或None（取消）
        """
        try:
            original = Image.open(file_path).convert("RGB")
        except Exception as e:
            messagebox.showerror("错误", f"无法读取截图：{str(e)}")
            return None
        
        # 当前设置
        cur_anchor_x = current.get('anchor_x') if current else None
        cur_anchor_y = current.get('anchor_y') if current else None
        cur_offset_x = current.get('offset_x', 0) if current else 0
        cur_offset_y = current.get('offset_y', 0) if current else 0
        
        # 创建临时对话框
        dialog = tk.Toplevel(self)
        dialog.title("设置分支截图锚点与偏移")
        try:
            screen_h = dialog.winfo_screenheight()
        except Exception:
            screen_h = 1080
        dialog.geometry(f"860x{min(700, max(560, screen_h - 160))}")
        _center_window(dialog, self)
        dialog.minsize(700, 520)
        dialog.transient(self)
        dialog.grab_set()
        try:
            self._set_window_icon(dialog)
        except:
            pass
        
        # 底部按钮先占位，避免窗口偏小时按钮被裁掉
        btn_f = ttk.Frame(dialog)
        btn_f.pack(side=tk.BOTTOM, fill=tk.X, pady=8)
        
        ttk.Label(dialog, text="点击截图预览选择基准点（红色十字），蓝色十字为最终操作点（含偏移）。").pack(pady=(10, 5))
        
        preview_frame = ttk.LabelFrame(dialog, text="截图预览", padding=8)
        preview_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=5)
        
        max_w, max_h = 580, 320
        scale = min(max_w / original.width, max_h / original.height, 1.0)
        preview_size = (max(1, int(original.width * scale)), max(1, int(original.height * scale)))
        # v1.10.4：改用统一降级方法，任何一步失败都不会中断窗口构建
        preview_photo = self._build_preview_photo(original, preview_size, dialog)

        margin = 80
        canvas_w = preview_size[0] + margin * 2
        canvas_h = preview_size[1] + margin * 2
        canvas = tk.Canvas(preview_frame, width=canvas_w, height=canvas_h, bg="#eeeeee")
        canvas.pack(expand=True)
        if preview_photo is not None:
            canvas.create_image(margin, margin, anchor=tk.NW, image=preview_photo)
            canvas.image = preview_photo  # 保持引用
        else:
            canvas.create_text(
                canvas_w // 2, canvas_h // 2,
                text="预览图加载失败，但窗口功能仍可正常使用。\n请在下方微调输入坐标。",
                fill="#666", justify=tk.CENTER
            )
        
        # 变量
        default_x = original.width // 2
        default_y = original.height // 2
        anchor_x_var = tk.IntVar(value=cur_anchor_x if cur_anchor_x is not None else default_x)
        anchor_y_var = tk.IntVar(value=cur_anchor_y if cur_anchor_y is not None else default_y)
        offset_x_var = tk.IntVar(value=cur_offset_x)
        offset_y_var = tk.IntVar(value=cur_offset_y)
        point_status_var = tk.StringVar()
        marker_ids = []
        
        def redraw_marker(*args):
            for item in marker_ids:
                canvas.delete(item)
            marker_ids.clear()
            base_x = margin + anchor_x_var.get() * scale
            base_y = margin + anchor_y_var.get() * scale
            final_x = margin + (anchor_x_var.get() + offset_x_var.get()) * scale
            final_y = margin + (anchor_y_var.get() + offset_y_var.get()) * scale
            marker_ids.extend([
                canvas.create_line(base_x - 10, base_y, base_x + 10, base_y, fill="red", width=2),
                canvas.create_line(base_x, base_y - 10, base_x, base_y + 10, fill="red", width=2),
                canvas.create_oval(base_x - 4, base_y - 4, base_x + 4, base_y + 4, outline="red", width=2),
                canvas.create_line(base_x, base_y, final_x, final_y, fill="#2468d4", width=2, dash=(4, 3)),
                canvas.create_line(final_x - 12, final_y, final_x + 12, final_y, fill="#0057d9", width=3),
                canvas.create_line(final_x, final_y - 12, final_x, final_y + 12, fill="#0057d9", width=3),
                canvas.create_oval(final_x - 5, final_y - 5, final_x + 5, final_y + 5, outline="#0057d9", width=2),
                canvas.create_text(final_x + 8, final_y - 10, anchor="sw", text="最终操作点", fill="#0057d9")
            ])
            point_status_var.set(
                f"截图尺寸：{original.width}×{original.height}  基准点：({anchor_x_var.get()}, {anchor_y_var.get()})  偏移：({offset_x_var.get()}, {offset_y_var.get()}) → 最终点：({anchor_x_var.get() + offset_x_var.get()}, {anchor_y_var.get() + offset_y_var.get()})"
            )
        
        def choose_point(event):
            x = event.x - margin
            y = event.y - margin
            if 0 <= x < preview_size[0] and 0 <= y < preview_size[1]:
                x_px = max(0, min(original.width - 1, int(round(x / scale))))
                y_px = max(0, min(original.height - 1, int(round(y / scale))))
                anchor_x_var.set(x_px)
                anchor_y_var.set(y_px)
                redraw_marker()
        
        canvas.bind("<Button-1>", choose_point)
        redraw_marker()
        ttk.Label(preview_frame, textvariable=point_status_var).pack(pady=(5, 0))
        
        # 控制区
        control_frame = ttk.Frame(dialog)
        control_frame.pack(fill=tk.X, padx=10, pady=5)
        
        ttk.Label(control_frame, text="X偏移：").grid(row=0, column=0, sticky='e', padx=5)
        ttk.Spinbox(control_frame, from_=-5000, to=5000, textvariable=offset_x_var, width=10).grid(row=0, column=1,
                                                                                                   padx=5)
        ttk.Label(control_frame, text="Y偏移：").grid(row=0, column=2, sticky='e', padx=5)
        ttk.Spinbox(control_frame, from_=-5000, to=5000, textvariable=offset_y_var, width=10).grid(row=0, column=3,
                                                                                                   padx=5)
        
        # 监视偏移变化重绘
        offset_x_var.trace_add("write", redraw_marker)
        offset_y_var.trace_add("write", redraw_marker)
        
        result = None
        
        def ok():
            nonlocal result
            result = {
                'image_path': file_path,
                'anchor_x':   anchor_x_var.get(),
                'anchor_y':   anchor_y_var.get(),
                'offset_x':   offset_x_var.get(),
                'offset_y':   offset_y_var.get()
            }
            dialog.destroy()
        
        def cancel():
            dialog.destroy()
        
        ttk.Button(btn_f, text="确定", style="Primary.TButton", command=ok).pack(side=tk.LEFT, padx=10, pady=4)
        ttk.Button(btn_f, text="取消", command=cancel).pack(side=tk.LEFT, padx=5, pady=4)
        
        self.wait_window(dialog)
        return result
    
    def refresh_screenshot_task_list(self):
        if not hasattr(self, "screenshot_task_list"):
            return
        
        self.screenshot_task_list.delete(0, tk.END)
        
        for i, task in enumerate(self.screenshot_engine.tasks):
            if task.get("type", "normal") == "branch":
                branches = task.get("branches", [])
                names = " / ".join(b.get("display_name", "截图") for b in branches)
                timeout = float(task.get("branch_timeout", 0.0))
                timeout_text = f"超时{timeout:.1f}s跳过" if timeout > 0 else "无限等待"
                hits = max((int(b.get("stop_after_hits", 0) or 0) for b in branches), default=0)
                target_text = f"，🎯累计命中{hits}次后停止" if hits > 0 else ""
                repeat_text = "，【连点】命中后连续执行" if task.get("repeat_until_miss") else ""
                verify_text = "，【点击校验】" if task.get("verify_click") else ""
                action_text = self._describe_action(branches[0] if branches else {})
                self.screenshot_task_list.insert(
                    tk.END,
                    f"【条件分支】命中任一即操作（{action_text}）并进入下一步：{names}（{timeout_text}{target_text}{repeat_text}{verify_text}）"
                )
                continue
            name = task.get("display_name") or os.path.basename(task["image_path"])
            ox = task.get("offset_x", 0);
            oy = task.get("offset_y", 0)
            ax = task.get("anchor_x");
            ay = task.get("anchor_y")
            threshold = task.get("threshold", 0.75)
            action_text = self._describe_action(task)
            wait_seconds = float(task.get("wait_seconds", 0.0))
            repeat_count = int(task.get("repeat_count", 1))
            point_text = "中心" if ax is None or ay is None else f"({ax},{ay})"
            final_text = "中心" if ax is None or ay is None else f"({ax + ox},{ay + oy})"
            hits = int(task.get("stop_after_hits", 0) or 0)
            target_text = f" | 🎯累计命中{hits}次后停止" if hits > 0 else ""
            adaptive_text = " | 未命中自动加滚" if task.get("adaptive_scroll") else ""
            verify_text = " | 点击后校验" if task.get("verify_click") else ""
            self.screenshot_task_list.insert(
                tk.END,
                f"{name} | {action_text}×{repeat_count}（每次重新识别） | 等待 {wait_seconds:g}s | "
                f"基准 {point_text} → 最终 {final_text} | 阈值 {threshold:.2f}{target_text}{adaptive_text}{verify_text}"
            )
    
    def _describe_action(self, task):
        """把任务的操作配置转成一行可读文字（用于列表显示）。"""
        action = task.get("action", "左键单击")
        if action == KEY_ACTION:
            combo = task.get("key_combo", "") or "未设置"
            return f"键盘[{combo}]"
        if action == TEXT_ACTION:
            text = str(task.get("key_text", ""))
            preview = text if len(text) <= 12 else text[:12] + "…"
            suffix = "+回车" if task.get("key_enter_after") else ""
            return f"文本[{preview}]{suffix}"
        if action in SCROLL_ACTIONS:
            return f"{action}×{task.get('scroll_notches', 5)}格"
        return action
    
    def edit_selected_screenshot_task(self, event=None):
        """双击列表项编辑截图任务"""
        selected = self.screenshot_task_list.curselection()
        if selected:
            # v1.10.3：窗口构建中途若抛异常，Tk 默认会静默吞掉，表现为
            # 「弹了个只有边框的空白窗口」。这里捕获并弹中文错误，便于定位。
            try:
                self.edit_screenshot_task()
            except Exception as e:
                import traceback
                detail = traceback.format_exc()
                try:
                    self.log_message(f"打开截图编辑窗口失败：{e}")
                except Exception:
                    pass
                messagebox.showerror(
                    "编辑窗口打开失败",
                    f"打开截图编辑窗口时出错：{e}\n\n"
                    f"详细信息（可复制反馈）：\n{detail[-1200:]}",
                    parent=self)
    
    def remove_screenshot_task(self):
        selected = self.screenshot_task_list.curselection()
        
        if not selected:
            messagebox.showwarning("提示", "请先选择要删除的截图任务")
            return
        
        index = selected[0]
        self.screenshot_engine.remove_task(index)
        self.refresh_screenshot_task_list()
    
    def move_screenshot_task_up(self):
        selected = self.screenshot_task_list.curselection()
        
        if not selected:
            return
        
        index = selected[0]
        self.screenshot_engine.move_up(index)
        self.refresh_screenshot_task_list()
        
        if index > 0:
            self.screenshot_task_list.selection_set(index - 1)
    
    def move_screenshot_task_down(self):
        selected = self.screenshot_task_list.curselection()
        
        if not selected:
            return
        
        index = selected[0]
        self.screenshot_engine.move_down(index)
        self.refresh_screenshot_task_list()
        
        if index < len(self.screenshot_engine.tasks) - 1:
            self.screenshot_task_list.selection_set(index + 1)
    
    def clear_screenshot_tasks(self):
        if messagebox.askyesno("确认", "确定清空所有截图任务吗？"):
            self.screenshot_engine.clear()
            self.refresh_screenshot_task_list()
            self.log_message("已清空截图任务")
    
    def _load_group_loop(self, group_name):
        """显示指定组的循环次数，并记住「输入框里这个数字属于哪个组」。"""
        if not hasattr(self, "screenshot_loop_var"):
            return
        self._loop_group_name = group_name
        self._loop_ui_loading = True
        try:
            self.screenshot_loop_var.set(self.screenshot_engine.get_group_loop(group_name))
        finally:
            self._loop_ui_loading = False

    def _commit_loop_var(self, group_name=None):
        """把输入框里的数字写进指定组（默认写进它所属的组）。
        输入框被清空/填了非数字时不写入任何组，直接恢复该组已保存的值。"""
        if not hasattr(self, "screenshot_loop_var"):
            return
        name = group_name or getattr(self, "_loop_group_name", None)
        if not name:
            return
        try:
            times = int(self.screenshot_loop_var.get())
        except Exception:
            self._load_group_loop(name)
            return
        self.screenshot_engine.set_group_loop(name, times)

    def _save_current_group_loop(self):
        """输入框控件回调：只有数字确实属于界面当前组时才保存。
        界面已切组但数字还没跟上的情况下只刷新显示，绝不把旧数字写进新组。"""
        if getattr(self, "_loop_ui_loading", False):
            return
        ui_group = ""
        if hasattr(self, "screenshot_group_var"):
            ui_group = self.screenshot_group_var.get().strip()
        loop_group = getattr(self, "_loop_group_name", None)
        if ui_group and loop_group and ui_group != loop_group:
            self._load_group_loop(ui_group)
            return
        self._commit_loop_var(loop_group or ui_group)

    def sync_screenshot_group_ui(self):
        """把界面显示同步到引擎当前组。
        队列 / 定时任务 / 混合组也会在后台切换组，以前不刷新界面，
        导致输入框里停留着上一组的数字，随后被写到别的组去。"""
        if not hasattr(self, "screenshot_group_var"):
            return
        try:
            focused = self.focus_get()
            if focused in (getattr(self, "screenshot_loop_spin", None),
                           getattr(self, "screenshot_group_combo", None)):
                return  # 用户正在编辑，别抢他的输入
        except Exception:
            pass
        name = self.screenshot_engine.active_group_name
        if (self.screenshot_group_var.get().strip() != name
                or getattr(self, "_loop_group_name", None) != name):
            self.refresh_screenshot_group_controls()

    def _poll_group_ui(self):
        """主线程轮询同步（不用后台线程直接操作 Tk，避免线程安全问题）。"""
        self._poll_group_ui_id = None
        try:
            if not self.winfo_exists():
                return
            self.sync_screenshot_group_ui()
            self._poll_group_ui_id = self.after(1000, self._poll_group_ui)
        except Exception:
            pass

    def _stop_group_ui_poll(self):
        """窗口销毁前取消待执行的轮询，避免 Tk 报 invalid command name。"""
        poll_id = getattr(self, "_poll_group_ui_id", None)
        if poll_id:
            try:
                self.after_cancel(poll_id)
            except Exception:
                pass
        self._poll_group_ui_id = None

    def destroy(self):
        self._stop_group_ui_poll()
        return super().destroy()

    def start_screenshot_click_mode(self):
        self._signal_task_activity()
        self._save_current_group_loop()
        # 后台任务可能把引擎切到别的组，启动时以界面上看到的组为准
        ui_group = ""
        if hasattr(self, "screenshot_group_var"):
            ui_group = self.screenshot_group_var.get().strip()
        if ui_group and ui_group != self.screenshot_engine.active_group_name:
            self.screenshot_engine.set_active_group(ui_group)
            self._load_group_loop(ui_group)
        self.screenshot_engine.start()
    
    def stop_screenshot_click_mode(self):
        self.screenshot_engine.stop()
    
    def update_screenshot_mode_status(self, text):
        if hasattr(self, "screenshot_mode_status_var"):
            self.screenshot_mode_status_var.set(text)
    
    def _show_step_settings_dialog(self, step_type, step_name, parent=None):
        """弹出步骤设置对话框，返回 (wait_seconds, auto_continue)，如果取消返回 None"""
        if parent is None:
            parent = self
        dialog = tk.Toplevel(parent)
        dialog.title("步骤设置")
        dialog.geometry("350x200")
        _center_window(dialog, parent)
        dialog.transient(parent)
        dialog.grab_set()
        self._set_window_icon(dialog)
        
        ttk.Label(dialog, text=f"步骤类型: {step_type}").pack(pady=5)
        ttk.Label(dialog, text=f"名称: {step_name}").pack(pady=5)
        
        # 等待时间
        wait_frame = ttk.Frame(dialog)
        wait_frame.pack(pady=5)
        ttk.Label(wait_frame, text="执行后等待(秒):").pack(side=tk.LEFT, padx=5)
        wait_var = tk.DoubleVar(value=0.0)
        ttk.Spinbox(wait_frame, from_=0, to=86400, increment=0.1, textvariable=wait_var, width=10).pack(side=tk.LEFT)
        
        # 自动继续
        auto_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(dialog, text="执行完后自动继续（不暂停）", variable=auto_var).pack(pady=5)
        
        result = [None]
        
        def on_ok():
            result[0] = (wait_var.get(), auto_var.get())
            dialog.destroy()
        
        def on_cancel():
            dialog.destroy()
        
        btn_frame = ttk.Frame(dialog)
        btn_frame.pack(pady=10)
        ttk.Button(btn_frame, text="确定", style="Primary.TButton", command=on_ok).pack(side=tk.LEFT, padx=5)
        ttk.Button(btn_frame, text="取消", command=on_cancel).pack(side=tk.LEFT, padx=5)
        
        parent.wait_window(dialog)
        return result[0]
    
    def update_total_progress(self, increment=1):
        """累加已处理事件并刷新总进度（线程安全，自动夹紧 0-100）"""
        lock = getattr(self, "_progress_lock", None)
        if lock is None:
            lock = self._progress_lock = threading.Lock()
        with lock:
            self.processed_events += increment
            total = max(0, int(getattr(self, "total_events", 0) or 0))
            done = max(0, int(self.processed_events))
            pct = (done / total * 100.0) if total else 0.0
        detail = f"({min(done, total)}/{total})" if total else ""
        self.update_progress(pct, detail)
    
    def create_script_group_dialog(self):
        scripts = self.script_manager.list_scripts()
        if not scripts:
            messagebox.showwarning("提示", "请先录制至少一个脚本")
            return
        
        dialog = tk.Toplevel(self)
        dialog.title("创建脚本组")
        dialog.geometry("520x560")
        _center_window(dialog, self)
        dialog.transient(self)
        dialog.grab_set()
        self._set_window_icon(dialog)
        
        ttk.Label(dialog, text="脚本组名称：").pack(pady=5)
        name_var = tk.StringVar(value="新脚本组")
        ttk.Entry(dialog, textvariable=name_var, width=40).pack(pady=5)
        
        ttk.Label(dialog, text="执行前提醒内容（组级别）：").pack(pady=5)
        notice_text = tk.Text(dialog, height=6, width=55)
        notice_text.insert(tk.END, "执行本脚本组前，请确认目标软件已打开、窗口位置正确。")
        notice_text.pack(pady=5)
        
        body = ttk.Frame(dialog)
        body.pack(fill=tk.BOTH, expand=True, padx=10, pady=5)
        
        left = ttk.LabelFrame(body, text="已有脚本（双击添加）")
        left.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=5)
        
        right = ttk.LabelFrame(body, text="脚本组内脚本（双击修改提醒）")
        right.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=5)
        
        available_list = tk.Listbox(left)
        available_list.pack(fill=tk.BOTH, expand=True)
        
        group_list = tk.Listbox(right)
        group_list.pack(fill=tk.BOTH, expand=True)
        
        for s in scripts:
            available_list.insert(tk.END, s)
        
        selected_scripts = []  # 存储字典 {name, notice}
        
        # ----- 添加脚本（支持重复）-----
        def add_script(script_name=None):
            if script_name is None:
                sel = available_list.curselection()
                if not sel:
                    return
                script_name = available_list.get(sel[0])
            # 弹出提醒输入
            notice = simpledialog.askstring(
                "脚本前置提醒",
                f"请输入执行脚本 '{script_name}' 的提醒内容（可为空）：",
                parent=dialog
            )
            if notice is None:
                return
            selected_scripts.append({"name": script_name, "notice": notice})
            refresh_group_list()
        
        # 双击可用脚本直接添加（更方便）
        def on_available_double_click(event):
            add_script()
        
        available_list.bind("<Double-Button-1>", on_available_double_click)
        
        def remove_script():
            sel = group_list.curselection()
            if not sel:
                return
            index = sel[0]
            selected_scripts.pop(index)
            refresh_group_list()
        
        def move_up():
            sel = group_list.curselection()
            if not sel or sel[0] == 0:
                return
            i = sel[0]
            selected_scripts[i - 1], selected_scripts[i] = selected_scripts[i], selected_scripts[i - 1]
            refresh_group_list(i - 1)
        
        def move_down():
            sel = group_list.curselection()
            if not sel or sel[0] >= len(selected_scripts) - 1:
                return
            i = sel[0]
            selected_scripts[i + 1], selected_scripts[i] = selected_scripts[i], selected_scripts[i + 1]
            refresh_group_list(i + 1)
        
        def refresh_group_list(select_index=None):
            group_list.delete(0, tk.END)
            for idx, item in enumerate(selected_scripts, start=1):
                name = item.get("name", "")
                notice = item.get("notice", "")
                preview = notice[:20] + ("..." if len(notice) > 20 else "")
                display = f"{idx}. {name} (提醒: {preview})"
                group_list.insert(tk.END, display)
            if select_index is not None:
                group_list.select_set(select_index)
        
        # 双击修改提醒
        def edit_notice(event):
            sel = group_list.curselection()
            if not sel:
                return
            index = sel[0]
            item = selected_scripts[index]
            new_notice = simpledialog.askstring(
                "修改提醒",
                f"请输入脚本 '{item['name']}' 的新提醒内容：",
                parent=dialog,
                initialvalue=item.get("notice", "")
            )
            if new_notice is not None:
                item["notice"] = new_notice
                refresh_group_list(index)
        
        group_list.bind("<Double-Button-1>", edit_notice)
        
        btns = ttk.Frame(dialog)
        btns.pack(pady=5)
        
        ttk.Button(btns, text="添加 →", command=add_script).pack(side=tk.LEFT, padx=3)
        ttk.Button(btns, text="移除 ←", command=remove_script).pack(side=tk.LEFT, padx=3)
        ttk.Button(btns, text="上移", command=move_up).pack(side=tk.LEFT, padx=3)
        ttk.Button(btns, text="下移", command=move_down).pack(side=tk.LEFT, padx=3)
        
        def confirm():
            group_name = name_var.get().strip()
            notice = notice_text.get("1.0", tk.END).strip()
            if not group_name:
                messagebox.showerror("错误", "请输入脚本组名称")
                return
            if not selected_scripts:
                messagebox.showerror("错误", "请至少添加一个脚本")
                return
            self.script_group_manager.save_group(group_name, selected_scripts, notice)
            self.refresh_script_list()
            self.log_message(f"已创建脚本组：{group_name}")
            dialog.destroy()
        
        ttk.Button(dialog, text="保存脚本组", style="Primary.TButton", command=confirm).pack(pady=10)
    
    def edit_selected_script_group(self):
        selected = self.script_list.curselection()
        if not selected:
            messagebox.showwarning("提示", "请先选择一个脚本组")
            return
        text = self.script_list.get(selected[0])
        if "[脚本组]" not in text:
            messagebox.showwarning("提示", "请选择脚本组名称")
            return
        group_name = text.replace("▶ [脚本组]", "").replace("▼ [脚本组]", "").strip()
        
        try:
            group = self.script_group_manager.load_group(group_name)
        except Exception as e:
            messagebox.showerror("错误", f"加载脚本组失败：{str(e)}")
            return
        
        scripts = group.get("scripts", [])  # 列表字典
        notice = group.get("notice", "")
        
        dialog = tk.Toplevel(self)
        dialog.title("编辑脚本组")
        dialog.geometry("520x560")
        _center_window(dialog, self)
        dialog.transient(self)
        dialog.grab_set()
        self._set_window_icon(dialog)
        
        ttk.Label(dialog, text="脚本组名称：").pack(pady=5)
        name_var = tk.StringVar(value=group_name)
        ttk.Entry(dialog, textvariable=name_var, width=40).pack(pady=5)
        
        ttk.Label(dialog, text="执行前提醒内容（组级别）：").pack(pady=5)
        notice_text = tk.Text(dialog, height=6, width=55)
        notice_text.insert(tk.END, notice)
        notice_text.pack(pady=5)
        
        body = ttk.Frame(dialog)
        body.pack(fill=tk.BOTH, expand=True, padx=10, pady=5)
        
        left = ttk.LabelFrame(body, text="所有脚本（双击添加）")
        left.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=5)
        
        right = ttk.LabelFrame(body, text="组内脚本（双击修改提醒）")
        right.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=5)
        
        available_list = tk.Listbox(left)
        available_list.pack(fill=tk.BOTH, expand=True)
        
        group_list = tk.Listbox(right)
        group_list.pack(fill=tk.BOTH, expand=True)
        
        all_scripts = self.script_manager.list_scripts()
        for s in all_scripts:
            available_list.insert(tk.END, s)
        
        selected_scripts = scripts.copy()  # 列表字典
        
        # ----- 添加脚本（支持重复）-----
        def add_script(script_name=None):
            if script_name is None:
                sel = available_list.curselection()
                if not sel:
                    return
                script_name = available_list.get(sel[0])
            # 弹出提醒输入
            notice_txt = simpledialog.askstring(
                "脚本前置提醒",
                f"请输入执行脚本 '{script_name}' 的提醒内容（可为空）：",
                parent=dialog
            )
            if notice_txt is None:
                return
            selected_scripts.append({"name": script_name, "notice": notice_txt})
            refresh_group_list()
        
        def on_available_double_click(event):
            add_script()
        
        available_list.bind("<Double-Button-1>", on_available_double_click)
        
        def remove_script():
            sel = group_list.curselection()
            if not sel:
                return
            index = sel[0]
            selected_scripts.pop(index)
            refresh_group_list()
        
        def move_up():
            sel = group_list.curselection()
            if not sel or sel[0] == 0:
                return
            i = sel[0]
            selected_scripts[i - 1], selected_scripts[i] = selected_scripts[i], selected_scripts[i - 1]
            refresh_group_list(i - 1)
        
        def move_down():
            sel = group_list.curselection()
            if not sel or sel[0] >= len(selected_scripts) - 1:
                return
            i = sel[0]
            selected_scripts[i + 1], selected_scripts[i] = selected_scripts[i], selected_scripts[i + 1]
            refresh_group_list(i + 1)
        
        def refresh_group_list(select_index=None):
            group_list.delete(0, tk.END)
            for idx, item in enumerate(selected_scripts, start=1):
                name = item.get("name", "")
                notice_preview = item.get("notice", "")
                preview = notice_preview[:20] + ("..." if len(notice_preview) > 20 else "")
                display = f"{idx}. {name} (提醒: {preview})"
                group_list.insert(tk.END, display)
            if select_index is not None:
                group_list.select_set(select_index)
        
        def edit_notice(event):
            sel = group_list.curselection()
            if not sel:
                return
            index = sel[0]
            item = selected_scripts[index]
            new_notice = simpledialog.askstring(
                "修改提醒",
                f"请输入脚本 '{item['name']}' 的新提醒内容：",
                parent=dialog,
                initialvalue=item.get("notice", "")
            )
            if new_notice is not None:
                item["notice"] = new_notice
                refresh_group_list(index)
        
        group_list.bind("<Double-Button-1>", edit_notice)
        
        # 初始填充
        refresh_group_list()
        
        btns = ttk.Frame(dialog)
        btns.pack(pady=5)
        
        ttk.Button(btns, text="添加 →", command=add_script).pack(side=tk.LEFT, padx=3)
        ttk.Button(btns, text="移除 ←", command=remove_script).pack(side=tk.LEFT, padx=3)
        ttk.Button(btns, text="上移", command=move_up).pack(side=tk.LEFT, padx=3)
        ttk.Button(btns, text="下移", command=move_down).pack(side=tk.LEFT, padx=3)
        
        def confirm():
            new_name = name_var.get().strip()
            new_notice = notice_text.get("1.0", tk.END).strip()
            if not new_name:
                messagebox.showerror("错误", "请输入脚本组名称")
                return
            if not selected_scripts:
                messagebox.showerror("错误", "请至少保留一个脚本")
                return
            if new_name != group_name:
                self.script_group_manager.delete_group(group_name)
            self.script_group_manager.save_group(new_name, selected_scripts, new_notice)
            self.refresh_script_list()
            self.log_message(f"已更新脚本组：{new_name}")
            dialog.destroy()
        
        ttk.Button(dialog, text="保存修改", style="Primary.TButton", command=confirm).pack(pady=10)
    
    def show_script_notice_dialog(self, script_name, notice):
        """显示脚本前置提醒，返回 'confirm'（执行）、'skip'（跳过）、'cancel'（终止）"""
        # 检测主窗口是否最小化
        was_iconic = self.wm_state() == 'iconic'
        
        # 如果最小化，先恢复并透明化，以便弹窗可见
        if was_iconic:
            self.deiconify()
            self.attributes('-alpha', 0.0)
            self.update()
        
        dialog = tk.Toplevel(self)
        self._set_window_icon(dialog)
        dialog.title(f"执行脚本前提醒 - {script_name}")
        dialog.geometry("480x340")
        _center_window(dialog, self)
        dialog.transient(self)
        dialog.grab_set()
        dialog.attributes('-topmost', True)
        
        ttk.Label(
            dialog,
            text=f"即将执行脚本：{script_name}",
            font=("微软雅黑", 11, "bold")
        ).pack(pady=10)
        
        text = tk.Text(dialog, height=8, width=55)
        text.pack(padx=10, pady=5)
        text.insert(tk.END, notice or "无提醒内容")
        text.configure(state=tk.DISABLED)
        
        result = {"action": "cancel"}  # 默认取消
        
        def confirm():
            result["action"] = "confirm"
            dialog.destroy()
        
        def skip():
            result["action"] = "skip"
            dialog.destroy()
        
        def cancel():
            result["action"] = "cancel"
            dialog.destroy()
        
        btns = ttk.Frame(dialog)
        btns.pack(pady=10)
        
        ttk.Button(btns, text="我已确认，继续执行", style="Primary.TButton", command=confirm).pack(side=tk.LEFT, padx=3)
        ttk.Button(btns, text="跳过此脚本", command=skip).pack(side=tk.LEFT, padx=3)
        ttk.Button(btns, text="停止执行", style="Warning.TButton", command=cancel).pack(side=tk.LEFT, padx=3)
        
        dialog.focus_force()
        self.wait_window(dialog)
        
        # 关闭对话框后，如果之前最小化，则恢复透明度并重新最小化
        if was_iconic:
            self.attributes('-alpha', 1.0)
            self.iconify()
        
        return result["action"]
    
    def add_selected_group_to_queue(self):
        selected = self.script_list.curselection()
        if not selected:
            messagebox.showwarning("提示", "请先选择脚本组")
            return
        
        text = self.script_list.get(selected[0])
        if "[脚本组]" not in text:
            messagebox.showwarning("提示", "请选择脚本组名称，不要选择组内脚本")
            return
        
        group_name = text.replace("▶ [脚本组]", "").replace("▼ [脚本组]", "").strip()
        
        # ---------- 如果队列为空，重置会话 ----------
        if not self.current_queue:
            self.active_group_session = None
            self.current_script_index = 0
        # -----------------------------------------
        
        self.current_queue.append({
            "type": "group",
            "name": group_name
        })
        
        self.queue_list.insert(tk.END, f"[脚本组] {group_name}")
        self.log_message(f"已添加脚本组到队列：{group_name}")
    
    def delete_selected_script_group(self):
        selected = self.script_list.curselection()
        if not selected:
            return
        
        text = self.script_list.get(selected[0])
        if "[脚本组]" not in text:
            messagebox.showwarning("提示", "请先选择脚本组")
            return
        
        group_name = text.replace("▶ [脚本组]", "").replace("▼ [脚本组]", "").strip()
        
        if messagebox.askyesno("确认删除", f"确定删除脚本组：{group_name} 吗？"):
            self.script_group_manager.delete_group(group_name)
            self.expanded_groups.discard(group_name)
            self.refresh_script_list()
            self.log_message(f"已删除脚本组：{group_name}")
    
    def calculate_total_events(self):
        """精确计算总事件数（考虑重复），兼容脚本和脚本组"""
        total = 0
        for item in self.current_queue:
            if isinstance(item, dict):
                if item.get("type") == "group":
                    group_name = item.get("name")
                    try:
                        group = self.script_group_manager.load_group(group_name)
                        for script_item in group.get("scripts", []):
                            script_name = script_item.get("name") if isinstance(script_item, dict) else script_item
                            events = self.script_manager.load_script(script_name)
                            total += len(events)  # 组内脚本默认执行1次
                    except Exception:
                        pass
                elif item.get("type") == "script":
                    script_name = item.get("name")
                    repeat = item.get("repeat", 1)
                    events = self.script_manager.load_script(script_name)
                    total += len(events) * repeat
            else:
                # 旧格式元组 (name, repeat, img_path, threshold)
                name, repeat, _, _ = item
                events = self.script_manager.load_script(name)
                total += len(events) * repeat
        return total
    
    def calculate_total_time(self, speed):
        """计算队列中所有脚本的总时间（考虑重复次数和速度），兼容脚本和脚本组"""
        total_time = 0.0
        for item in self.current_queue:
            if isinstance(item, dict):
                if item.get("type") == "group":
                    group_name = item.get("name")
                    try:
                        group = self.script_group_manager.load_group(group_name)
                        for script_item in group.get("scripts", []):
                            script_name = script_item.get("name") if isinstance(script_item, dict) else script_item
                            events = self.script_manager.load_script(script_name)
                            if events:
                                total_time += events[-1][0]  # 组内脚本默认执行1次
                    except Exception:
                        pass
                elif item.get("type") == "script":
                    script_name = item.get("name")
                    repeat = item.get("repeat", 1)
                    events = self.script_manager.load_script(script_name)
                    if events:
                        total_time += events[-1][0] * repeat
            else:
                # 旧格式元组 (name, repeat, img_path, threshold)
                name, repeat, _, _ = item
                events = self.script_manager.load_script(name)
                if events:
                    total_time += events[-1][0] * repeat
        return total_time / speed if speed > 0 else total_time
    
    def format_duration(self, seconds):
        """将秒数格式化为 时:分:秒"""
        seconds = int(round(seconds))
        hours = seconds // 3600
        minutes = (seconds % 3600) // 60
        seconds = seconds % 60
        time_parts = []
        if hours > 0:
            time_parts.append(f"{hours}时")
        if minutes > 0 or hours > 0:
            time_parts.append(f"{minutes}分")
        time_parts.append(f"{seconds}秒")
        return "".join(time_parts)
    
    def on_window_resize(self, event):
        """处理窗口缩放变化"""
        if sys.platform == "win32":
            new_scale = self.dpi_scaler.get_scaling_factor()
            if new_scale != self.current_scale:
                self.log_message(f"检测到DPI缩放变化 {self.current_scale} -> {new_scale}")
                self.current_scale = new_scale
                self.player.dpi_scale = new_scale  # 更新播放器的DPI缩放
    
    # ==================== 在线更新 ====================
    def _base_window_title(self):
        return f"喵想奇记 v{APP_VERSION} - 版权所有 © 爱吃蟹黄先生"

    def _set_update_title(self, text=""):
        """把更新进度写在软件抬头（标题栏），不弹模态窗、不抢输入焦点。"""
        def apply():
            try:
                if text:
                    self.title(f"喵想奇记 v{APP_VERSION} | {text} - 版权所有 © 爱吃蟹黄先生")
                else:
                    self.title(self._base_window_title())
            except Exception:
                pass
        try:
            # 主线程立即刷新；下载线程走事件队列，避免跨线程直接操作 Tk
            if threading.current_thread() is threading.main_thread():
                apply()
            else:
                self.after(0, apply)
        except Exception:
            pass

    def _has_running_tasks(self):
        """是否还有自动化任务在跑（顺带复位僵死状态），用于更新完成后延迟重启。"""
        try:
            sched = getattr(self, "scheduler", None)
            if sched is not None:
                if sched._automation_busy():
                    return True
                # 有定时任务正在排队等补跑，也算「还有事没做完」，别在这时重启
                if getattr(sched, "_deferred_since", None):
                    return True
        except Exception:
            pass
        try:
            return bool(self.player.is_playing or self.screenshot_engine.running)
        except Exception:
            return False

    # ---------- 保持唤醒（防空闲自动锁屏） ----------
    def _signal_task_activity(self):
        """任务有活动：打时间戳。tick 据此在混合组步骤间隙也保持唤醒。"""
        try:
            self._last_task_signal = time.time()
        except Exception:
            pass

    def _apply_keep_awake(self, active):
        """向 Windows 申请/释放保持唤醒，避免重复调用。"""
        if self._keep_awake_active == bool(active):
            return
        try:
            if active:
                _set_thread_execution_state(
                    ES_CONTINUOUS | ES_SYSTEM_REQUIRED | ES_DISPLAY_REQUIRED)
            else:
                _set_thread_execution_state(ES_CONTINUOUS)
            self._keep_awake_active = bool(active)
            if active:
                self.log_message("保持唤醒已开启：任务运行期间不会空闲息屏/睡眠/自动锁屏")
            else:
                self.log_message("保持唤醒已释放：系统恢复空闲锁屏设置")
        except Exception:
            pass

    def _keep_awake_tick(self):
        """主线程每秒判决：有任务在跑、或最近 90 秒内有任务活动，就保持唤醒。"""
        try:
            recent = (time.time() - self._last_task_signal) < 90
            busy = recent or self._has_running_tasks()
            self._apply_keep_awake(self.keep_awake_enabled and busy)
        except Exception:
            pass
        finally:
            try:
                self.after(1000, self._keep_awake_tick)
            except Exception:
                pass

    def set_keep_awake_enabled(self, enabled):
        """保存「保持唤醒」开关；关闭时立即释放唤醒状态。"""
        self.keep_awake_enabled = bool(enabled)
        self.app_settings["keep_awake_enabled"] = self.keep_awake_enabled
        save_app_settings(self.app_settings)
        if not self.keep_awake_enabled:
            self._apply_keep_awake(False)
        self.log_message("保持唤醒已" + ("开启（任务运行时防自动锁屏）" if enabled else "关闭"))

    def _startup_update_housekeeping(self):
        """启动收尾：① 清理上次自动更新遗留的旧程序 ② 若刚完成更新则展示
        更新内容 ③ 后台检查新版本。"""
        # 1) 清理更新时被改名的旧 exe（运行中无法删除，留给本次启动清理）
        try:
            exe = Path(sys.executable)
            old = exe.with_name(exe.name + ".old")
            if getattr(sys, "frozen", False) and old.exists():
                old.unlink()
        except Exception:
            pass
        # 2) 刚完成更新 → 展示本次更新内容
        ver, text = read_pending_changelog()
        if ver:
            clear_pending_changelog()
            if ver == APP_VERSION and text:
                self.after(600, lambda: self._show_changelog_window(
                    f"✅ 已更新到 v{ver}", text))
        # 3) 自动检查新版本（静默，失败不打扰）
        self.check_for_updates(manual=False)

    def check_for_updates(self, manual=False):
        """检查更新：后台请求 GitHub 上的 latest.json，有新版弹更新框。
        manual=True 时无论结果都给出提示。"""
        if not getattr(sys, "frozen", False):
            if manual:
                messagebox.showinfo("检查更新", "开发模式下不支持自动更新。")
            return

        def worker():
            info, err = None, None
            try:
                info = _fetch_latest_release_info()
            except Exception as e:
                err = f"{type(e).__name__}: {e}"
                low = str(e).lower()
                if "certificate_verify_failed" in low or "certificate verify failed" in low:
                    err += ("\n\n这是 Win7 系统根证书过旧导致的 HTTPS 校验失败，"
                            "不是网络故障。请到 GitHub 项目主页 "
                            "https://github.com/H-ZHOWEI/miaoxiangqiji-home "
                            "手动下载最新版覆盖安装一次，之后即可正常自动更新。")

            def apply():
                if err is not None:
                    if manual:
                        messagebox.showwarning(
                            "检查更新", f"检查更新失败，请检查网络后重试：\n{err}")
                    return
                remote = str(info.get("version", ""))
                if _version_tuple(remote) > _version_tuple(APP_VERSION):
                    self._prompt_update_when_idle(info)
                elif manual:
                    messagebox.showinfo(
                        "检查更新", f"当前已是最新版本 v{APP_VERSION}。")

            try:
                self.after(0, apply)
            except Exception:
                pass

        threading.Thread(target=worker, daemon=True).start()

    def _prompt_update_when_idle(self, info, announced=False):
        """发现新版本但正有自动化任务在跑时，不打断用户，等任务结束后再弹窗。"""
        if getattr(self, "_update_in_progress", False):
            return  # 更新已在进行，别再弹一次提示
        try:
            busy = self._has_running_tasks()
        except Exception:
            busy = False
        if busy:
            if not announced:
                self.log_message(
                    f"⏫ 发现新版本 v{info.get('version', '?')}，将在当前自动化任务"
                    "结束后再提示更新（不影响当前任务）")
            try:
                self.after(5000, lambda: self._prompt_update_when_idle(
                    info, announced=True))
            except Exception:
                pass
            return
        self._show_update_dialog(info)

    def _show_update_dialog(self, info):
        """发现新版本：展示版本号 + 更新内容，用户选『立即更新』或『以后再说』。"""
        remote = str(info.get("version", "?"))
        changelog = str(info.get("changelog", "") or "（暂无更新说明）")
        if getattr(self, "_update_dialog", None) is not None and \
                self._update_dialog.winfo_exists():
            try:
                self._update_dialog.lift()
                self._update_dialog.focus_force()
            except Exception:
                pass
            return
        dlg = tk.Toplevel(self)
        self._update_dialog = dlg
        dlg.title("发现新版本")
        dlg.resizable(True, True)
        # 不 grab_set()：模态锁会让主窗口最小化后无法再获得输入（v1.2.0 修复）
        dlg.transient(self)
        dlg.bind("<Destroy>", lambda e: setattr(self, "_update_dialog", None))
        frm = ttk.Frame(dlg, padding=12)
        frm.pack(fill=tk.BOTH, expand=True)
        ttk.Label(frm, text=(
            f"发现新版本 v{remote}（当前 v{APP_VERSION}），是否立即更新？"),
            font=("Microsoft YaHei", 11, "bold")).pack(anchor=tk.W)
        ttk.Label(frm, text="本次更新内容：").pack(anchor=tk.W, pady=(8, 2))
        txt = tk.Text(frm, height=10, width=52, wrap="word", state=tk.NORMAL)
        txt.pack(fill=tk.BOTH, expand=True)
        txt.insert("1.0", changelog)
        txt.config(state=tk.DISABLED)
        btns = ttk.Frame(frm)
        btns.pack(fill=tk.X, pady=(10, 0))
        ttk.Button(btns, text="立即更新",
                   command=lambda: self._start_update_download(info, dlg)
                   ).pack(side=tk.RIGHT, padx=(8, 0))
        ttk.Button(btns, text="以后再说",
                   command=dlg.destroy).pack(side=tk.RIGHT)
        dlg.update_idletasks()
        try:  # 居中显示
            w, h = dlg.winfo_width(), dlg.winfo_height()
            x = self.winfo_rootx() + (self.winfo_width() - w) // 2
            y = self.winfo_rooty() + (self.winfo_height() - h) // 3
            dlg.geometry(f"+{max(0, x)}+{max(0, y)}")
        except Exception:
            pass

    def _start_update_download(self, info, prompt_dlg=None):
        """立即更新：后台下载，进度显示在抬头 + 非模态小窗，全程不影响软件使用。"""
        if getattr(self, "_update_in_progress", False):
            self.log_message("更新已在进行中，请勿重复启动")
            return
        self._update_in_progress = True
        try:
            if prompt_dlg is not None:
                prompt_dlg.destroy()
        except Exception:
            pass
        urls = _pick_exe_urls(info)
        if not urls:
            self._update_in_progress = False
            messagebox.showerror("更新失败", "新版本下载地址缺失，请到 GitHub "
                                             "项目主页手动下载。")
            return
        self._set_update_title("正在连接更新服务器…")
        dlg = tk.Toplevel(self)
        dlg.title("正在更新")
        dlg.resizable(False, False)
        # 关键修复：不 grab_set()、不 transient()。
        # 老版本用「模态进度窗 + transient(主窗口)」，主窗口一最小化，
        # 输入焦点就锁在跟着隐藏的对话框上，软件再也点不开。
        # 现在下载在后台线程跑，主窗口可正常使用、最小化、跑任务。
        self._update_progress_dlg = dlg
        frm = ttk.Frame(dlg, padding=14)
        frm.pack(fill=tk.BOTH, expand=True)
        status = ttk.Label(frm, text="正在连接服务器…")
        status.pack(anchor=tk.W)
        bar = ttk.Progressbar(frm, length=320, maximum=100, value=0)
        bar.pack(fill=tk.X, pady=8)
        cancel = Event()

        def do_cancel():
            cancel.set()
            status.config(text="正在取消…")

        ttk.Button(frm, text="取消", command=do_cancel).pack(anchor=tk.E)
        # 关掉小窗只是隐藏，下载继续，抬头仍显示进度
        dlg.protocol("WM_DELETE_WINDOW", dlg.withdraw)
        dlg.update_idletasks()
        try:
            w, h = dlg.winfo_width(), dlg.winfo_height()
            x = self.winfo_rootx() + (self.winfo_width() - w) // 2
            y = self.winfo_rooty() + (self.winfo_height() - h) // 3
            dlg.geometry(f"+{max(0, x)}+{max(0, y)}")
        except Exception:
            pass

        def ui(fn):
            def safe():
                try:
                    fn()
                except Exception:
                    pass  # 进度小窗被关掉后控件已销毁，忽略即可
            try:
                self.after(0, safe)
            except Exception:
                pass

        def worker():
            # 临时文件名带上目标版本号：绝不再复用旧版本残留的半截下载，
            # 否则断点续传会把「旧版本前半段 + 新版本后半段」拼成一个
            # 大小恰好正确但内容损坏的 exe（解压时报 decompression -3）
            ver = str(info.get("version") or APP_VERSION)
            tmp = Path(sys.executable).with_name(
                f"{Path(sys.executable).stem}.v{ver}.update")

            def pcb(done, total, speed):
                if total:
                    pct = int(done * 100 / total)
                    mb, tmb = done / 1048576, total / 1048576
                    text = (f"正在下载更新包… {pct}%"
                            f"（{mb:.1f}/{tmb:.1f} MB，{speed/1048576:.2f} MB/s）")
                else:
                    pct = 0
                    text = (f"正在下载更新包… {done/1048576:.1f} MB"
                            f"（{speed/1048576:.2f} MB/s）")
                # 抬头进度：不依赖任何弹窗，最小化或关掉小窗也照样能看到
                self._set_update_title(text)
                ui(lambda p=pct, t=text: (
                    bar.config(value=p), status.config(text=t)))

            try:
                _download_file_adaptive(urls, tmp, pcb, cancel)
                if cancel.is_set():
                    raise InterruptedError("用户取消")
                # SHA256 完整性校验：防止残留半截包被续传拼接、或镜像缓存串包。
                # 校验失败 → 删掉临时文件从头完整重下一次；再失败就放弃替换
                expected = _pick_exe_sha256(info)
                if expected and not _verify_sha256(tmp, expected):
                    self._set_update_title("更新包校验失败，正在重新下载…")
                    ui(lambda: status.config(text="更新包校验失败，正在重新完整下载…"))
                    self.log_message("⚠️ 更新包 SHA256 校验失败，删除后重新完整下载…")
                    try:
                        tmp.unlink()
                    except Exception:
                        pass
                    _download_file_adaptive(urls, tmp, pcb, cancel)
                    if cancel.is_set():
                        raise InterruptedError("用户取消")
                    if not _verify_sha256(tmp, expected):
                        raise RuntimeError(
                            "更新包完整性校验失败（SHA256 不匹配），已停止替换，"
                            "请稍后重试或到项目主页手动下载")
                    self.log_message("✅ 重新下载后校验通过")
            except InterruptedError:
                try:
                    tmp.unlink()
                except Exception:
                    pass
                def cancelled():
                    try:
                        dlg.destroy()
                    except Exception:
                        pass
                    self._set_update_title("")
                    self._update_in_progress = False
                    self.log_message("已取消更新。")
                ui(cancelled)
                return
            except Exception as e:
                try:
                    tmp.unlink()
                except Exception:
                    pass

                def fail():
                    try:
                        dlg.destroy()
                    except Exception:
                        pass
                    self._set_update_title("")
                    self._update_in_progress = False
                    messagebox.showerror(
                        "更新失败", f"下载更新包失败：\n{e}\n\n"
                        "请检查网络后重试，或到 GitHub 项目主页手动下载。")
                ui(fail)
                return
            ui(lambda: self._finalize_update(info, tmp, dlg))

        threading.Thread(target=worker, daemon=True).start()

    def _finalize_update(self, info, tmp_path, dlg=None):
        """下载完成：替换程序文件 → 等正在跑的任务结束 → 提示更新完毕 → 自动重启。"""
        ver = str(info.get("version", APP_VERSION))
        changelog = str(info.get("changelog", "") or "")
        try:
            if dlg is not None:
                dlg.destroy()
        except Exception:
            pass
        self._set_update_title("更新包已就绪，正在准备替换程序…")
        exe = Path(sys.executable).resolve()
        old = exe.with_name(exe.name + ".old")
        try:
            write_pending_changelog(ver, changelog)
            if old.exists():
                old.unlink()
            os.rename(exe, old)          # 运行中的 exe 允许改名
            shutil.move(str(tmp_path), str(exe))
        except Exception as e:
            clear_pending_changelog()
            self._set_update_title("")
            self._update_in_progress = False
            messagebox.showerror(
                "更新失败", f"替换程序文件失败：\n{e}\n\n"
                "请关闭杀毒软件后重试，或到 GitHub 项目主页手动下载覆盖。")
            return
        # 新 exe 已就位，但先不重启：还有任务在跑就等它结束，绝不打断用户
        self.log_message(f"✅ v{ver} 更新包已就位，检查是否还有正在运行的任务…")
        self._wait_tasks_before_restart(ver, waited=0)

    def _wait_tasks_before_restart(self, ver, waited=0):
        """更新包已就位：还有任务在跑就先等它结束（每秒检查），空闲后再提醒并重启。"""
        if self._has_running_tasks():
            self._set_update_title(f"v{ver} 已就绪 · 等待当前任务结束后重启…")
            if waited % 60 == 0:
                self.log_message(
                    f"⏳ 更新 v{ver} 已就绪，仍有自动化任务在运行，结束后再提醒并重启")
            if waited < 1800:  # 30 分钟兜底，避免任务异常卡住导致更新永不生效
                self.after(1000, lambda: self._wait_tasks_before_restart(ver, waited + 1))
                return
            self.log_message("⚠️ 等待任务结束超过 30 分钟，更新将继续重启")
        self._announce_update_done(ver)

    def _announce_update_done(self, ver, seconds=5):
        """非模态提示「更新完毕」，倒计时结束自动重启；期间又开任务则继续等待。"""
        self._set_update_title(f"v{ver} 更新完毕，即将自动重启")
        try:
            old_win = getattr(self, "_update_done_win", None)
            if old_win is not None and old_win.winfo_exists():
                old_win.destroy()
        except Exception:
            pass
        win = tk.Toplevel(self)
        self._update_done_win = win
        win.title("更新完毕")
        win.resizable(False, False)
        frm = ttk.Frame(win, padding=14)
        frm.pack(fill=tk.BOTH, expand=True)
        label = ttk.Label(frm, text=f"✅ 已更新到 v{ver}\n软件将在 {seconds} 秒后自动重启",
                          font=("Microsoft YaHei", 10))
        label.pack(anchor=tk.W)
        ttk.Button(frm, text="立即重启",
                   command=lambda: self._relaunch_for_update(ver)).pack(
                       anchor=tk.E, pady=(10, 0))
        # 关掉提示窗只是隐藏，倒计时照走，最后仍会自动重启
        win.protocol("WM_DELETE_WINDOW", win.withdraw)
        win.update_idletasks()
        try:
            w, h = win.winfo_width(), win.winfo_height()
            x = self.winfo_rootx() + (self.winfo_width() - w) // 2
            y = self.winfo_rooty() + (self.winfo_height() - h) // 3
            win.geometry(f"+{max(0, x)}+{max(0, y)}")
        except Exception:
            pass

        def tick(remain):
            if getattr(self, "_update_restarting", False):
                return
            if self._has_running_tasks():
                # 用户又启动了任务：撤掉提示，回到等待状态
                try:
                    win.destroy()
                except Exception:
                    pass
                self._set_update_title(f"v{ver} 已就绪 · 等待当前任务结束后重启…")
                self.log_message("检测到又开始执行任务，重启继续延后，等任务结束再提醒")
                self.after(1000, lambda: self._wait_tasks_before_restart(ver, waited=0))
                return
            if remain <= 0:
                self._relaunch_for_update(ver)
                return
            try:
                if win.winfo_exists():
                    label.config(text=f"✅ 已更新到 v{ver}\n软件将在 {remain} 秒后自动重启")
            except Exception:
                pass
            self.after(1000, lambda: tick(remain - 1))

        self.after(1000, lambda: tick(seconds - 1))

    def _relaunch_for_update(self, ver):
        """启动新版本并退出当前进程（只执行一次）。"""
        if getattr(self, "_update_restarting", False):
            return
        self._update_restarting = True
        exe = Path(sys.executable).resolve()
        try:
            child_env = _clean_child_env_for_relaunch()
            subprocess.Popen([str(exe)], cwd=str(exe.parent), env=child_env,
                             close_fds=True)
        except Exception as e:
            self._update_restarting = False
            self._update_in_progress = False
            self._set_update_title("")
            messagebox.showerror("更新失败", f"新版本已就位，但自动启动失败：\n{e}\n"
                                             f"请手动运行：\n{exe}")
            return
        self.log_message(f"✅ 已更新到 v{ver}，正在重启…")
        self.after(300, self._quit_for_update)

    def _quit_for_update(self):
        """更新重启前的退出：不做多余询问，直接结束当前进程。"""
        try:
            self.destroy()
        except Exception:
            pass
        os._exit(0)

    def _show_changelog_window(self, title, text):
        """更新完成后的『本次更新内容』弹窗。"""
        win = tk.Toplevel(self)
        win.title(title)
        win.resizable(True, True)
        frm = ttk.Frame(win, padding=12)
        frm.pack(fill=tk.BOTH, expand=True)
        ttk.Label(frm, text=title, font=("Microsoft YaHei", 11, "bold")
                  ).pack(anchor=tk.W)
        ttk.Label(frm, text="本次更新内容：").pack(anchor=tk.W, pady=(8, 2))
        txt = tk.Text(frm, height=12, width=54, wrap="word")
        txt.pack(fill=tk.BOTH, expand=True)
        txt.insert("1.0", text)
        txt.config(state=tk.DISABLED)
        ttk.Button(frm, text="知道了", command=win.destroy).pack(
            anchor=tk.E, pady=(10, 0))
        win.update_idletasks()
        try:
            w, h = win.winfo_width(), win.winfo_height()
            x = self.winfo_rootx() + (self.winfo_width() - w) // 2
            y = self.winfo_rooty() + (self.winfo_height() - h) // 3
            win.geometry(f"+{max(0, x)}+{max(0, y)}")
        except Exception:
            pass

    def on_font_scale_changed(self, event=None):
        """顶栏「字体」下拉框：实时调整界面字体大小并保存，重启后仍生效。"""
        text = (self.font_scale_var.get() or "100%").replace("%", "").strip()
        try:
            scale = int(text) / 100.0
        except Exception:
            scale = 1.0
        self.font_scale = max(0.7, min(2.0, scale))
        try:
            self.tk.call('tk', 'scaling', self._base_tk_scaling * self.font_scale)
        except Exception:
            pass
        self.app_settings["font_scale"] = self.font_scale
        try:
            save_app_settings(self.app_settings)
        except Exception:
            pass
        try:
            self.update_idletasks()
        except Exception:
            pass
        self.log_message(f"界面字体大小已调整为 {self.font_scale_var.get()}"
                         f"（实时生效并已保存，下次启动沿用）")

    def on_search_focus_in(self, event):
        """当搜索框获得焦点时处理提示文字"""
        if self.search_entry.get() == "输入脚本名称搜索...":
            self.search_entry.delete(0, tk.END)
            self.search_entry.configure(foreground='black')
    
    def on_search_focus_out(self, event):
        """当搜索框失去焦点时处理提示文字"""
        if not self.search_entry.get():
            self.search_entry.insert(0, "输入脚本名称搜索...")
            self.search_entry.configure(foreground='grey')
    
    def on_search_key_release(self, event):
        """按键释放时触发搜索"""
        self.refresh_script_list()
    
    def _log_tag_for(self, message):
        """按日志内容判定高亮级别：失败 > 警告 > 成功 > 关键操作 > 步骤 > 普通"""
        text = str(message)
        rules = (
            ("err", ("错误", "失败", "异常", "出错", "无法", "未能", "已超时")),
            ("warn", ("警告", "超时", "跳过", "取消", "未识别", "未找到",
                      "已忽略", "防死机", "未匹配")),
            ("ok", ("成功", "完成", "已启动", "已保存", "已恢复", "✅")),
            ("key", ("定时任务", "按键触发", "截图流程", "倒计时", "已停止")),
            ("step", ("执行脚本", "执行任务", "任务", "步骤", "开始执行", "开始运行")),
        )
        for tag, keywords in rules:
            for kw in keywords:
                if kw in text:
                    return tag
        return "msg"

    def log_message(self, message):
        timestamp = time.strftime("[%Y-%m-%d %H:%M:%S] ")
        text = str(message)
        tag = self._log_tag_for(text)

        def safe_log():
            try:
                self.log_text.configure(state=tk.NORMAL)
                self.log_text.insert(tk.END, timestamp, ("ts",))
                self.log_text.insert(tk.END, f"{text}\n", (tag,))
                # 日志过长时裁掉最旧的部分，避免长时间运行后界面变卡
                try:
                    lines = int(self.log_text.index("end-1c").split(".")[0])
                    if lines > LOG_MAX_LINES:
                        self.log_text.delete("1.0", f"{lines - LOG_MAX_LINES}.0")
                except Exception:
                    pass
                self.log_text.configure(state=tk.DISABLED)
                self.log_text.see(tk.END)  # 滚动到底部
            except Exception:
                pass

        self.after(0, safe_log)
    
    def _auto_ui_scale(self, event=None):
        """统一UI防溢出保护：窗口缩放时保持控件可见。"""
        try:
            w = self.winfo_width()
            h = self.winfo_height()
            if w < 900 or h < 600:
                return
        except:
            pass
    
    def _apply_maximized_launch(self, screen_w, screen_h):
        """启动时让窗口铺满屏幕：优先最大化，失败则按屏幕尺寸铺满。"""
        if getattr(self, "_maximize_done", False):
            return
        try:
            self.state("zoomed")          # Windows：最大化，仍保留任务栏
            self._maximize_done = True
            return
        except Exception:
            pass
        try:
            self.attributes("-zoomed", True)   # 其它平台的 Tk 写法
            self._maximize_done = True
            return
        except Exception:
            pass
        try:
            self.geometry(f"{screen_w}x{screen_h}+0+0")
        except Exception:
            pass

    def setup_ui(self):
        # ---------- 主题样式 ----------
        self.style = ttk.Style()
        self.style.theme_use('clam')
        self.style.configure('TFrame', background='#f0f0f0')
        self.style.configure('TLabel', background='#f0f0f0', font=('微软雅黑', 9))
        self.style.configure('TButton', font=('微软雅黑', 9), padding=5)
        self.style.configure('Primary.TButton', foreground='white', background='#0078d4')
        self.style.configure('Warning.TButton', foreground='white', background='#dc3545')
        self.style.configure('TLabelframe', font=('微软雅黑', 9, 'bold'))
        self.style.map('Primary.TButton',
                       background=[('active', '#006cbd'), ('pressed', '#005a9e')])
        self.style.map('Warning.TButton',
                       background=[('active', '#c82333'), ('pressed', '#bd2130')])
        
        # 供主界面和“高级设置”对话框共用的变量
        self.trigger_key_var = tk.StringVar(
            value=str(self.app_settings.get("screenshot_trigger_key", "ctrl+alt+1")))
        self.trigger_status_var = tk.StringVar(value="未启用")
        self.screenshot_mode_status_var = tk.StringVar(value="未开始")
        self.screenshot_timeout_var = tk.IntVar(
            value=int(round(self.screenshot_step_timeout_minutes)))
        self.screenshot_skip_streak_var = tk.IntVar(
            value=max(0, int(self.app_settings.get("screenshot_max_skip_streak", 10) or 0)))
        # 拟人化输入（随机抖动）设置变量
        self.jitter_enabled_var = tk.BooleanVar(
            value=bool(self.app_settings.get("jitter_enabled", False)))
        self.jitter_px_var = tk.IntVar(
            value=max(0, min(20, int(self.app_settings.get("jitter_px", 2) or 0))))
        self.jitter_delay_var = tk.IntVar(
            value=max(0, min(3000, int(self.app_settings.get("jitter_delay_ms", 300) or 0))))
        self.jitter_press_var = tk.IntVar(
            value=max(0, min(500, int(self.app_settings.get("jitter_press_ms", 30) or 0))))
        self.jitter_move_var = tk.IntVar(
            value=max(0, min(12, int(self.app_settings.get("jitter_move_steps", 0) or 0))))
        
        # ---------- 根容器（网格：顶栏 / 主体 / 日志 / 底部控制） ----------
        root = ttk.Frame(self, padding=(10, 8, 10, 6))
        root.pack(fill=tk.BOTH, expand=True)
        root.columnconfigure(0, weight=1)
        root.rowconfigure(1, weight=4, minsize=300)   # 主体两列
        root.rowconfigure(2, weight=3, minsize=200)   # 执行日志（留足空间）
        
        # ---------- 顶栏 ----------
        toolbar = ttk.Frame(root)
        toolbar.grid(row=0, column=0, sticky="ew", pady=(0, 8))
        
        ttk.Label(toolbar, text="搜索：").pack(side=tk.LEFT)
        self.search_entry = ttk.Entry(toolbar, width=30)
        self.search_entry.pack(side=tk.LEFT, padx=(0, 4))
        self.search_entry.insert(0, "输入脚本名称搜索...")
        self.search_entry.configure(foreground='grey')
        self.search_entry.bind("<FocusIn>", self.on_search_focus_in)
        self.search_entry.bind("<FocusOut>", self.on_search_focus_out)
        self.search_entry.bind("<KeyRelease>", self.on_search_key_release)
        ttk.Button(toolbar, text="搜索", style='Primary.TButton',
                   command=self.refresh_script_list).pack(side=tk.LEFT)
        
        # 右侧：常用入口
        ttk.Button(toolbar, text="开始录制", style='Primary.TButton',
                   command=self.safe_toggle_recording).pack(side=tk.RIGHT, padx=2)
        ttk.Button(toolbar, text="停止录制", style='Warning.TButton',
                   command=self.safe_stop_recording).pack(side=tk.RIGHT, padx=2)
        ttk.Button(toolbar, text="手机联动（已停用）" if _phone_link is not None
                   and _phone_link.PHONE_LINK_DISABLED else "手机联动",
                   command=self.open_phone_link_dialog).pack(side=tk.RIGHT, padx=(12, 2))
        ttk.Button(toolbar, text="定时任务",
                   command=self.open_task_manager).pack(side=tk.RIGHT, padx=(2, 2))
        ttk.Button(toolbar, text="组管理",
                   command=self.open_group_manager_dialog).pack(side=tk.RIGHT, padx=2)
        ttk.Button(toolbar, text="截图高级设置",
                   command=self.open_screenshot_advanced_dialog).pack(side=tk.RIGHT, padx=2)
        # 字体大小（界面缩放）：换设备不适配时可在这里调大调小，实时生效并记住
        ttk.Label(toolbar, text="字体：").pack(side=tk.RIGHT, padx=(8, 0))
        self.font_scale_var = tk.StringVar(
            value=f"{int(round(self.font_scale * 100))}%")
        self.font_scale_combo = ttk.Combobox(toolbar, width=5, state="readonly",
                                             values=["70%", "80%", "90%", "100%",
                                                     "110%", "125%", "150%", "175%", "200%"],
                                             textvariable=self.font_scale_var)
        self.font_scale_combo.pack(side=tk.RIGHT)
        self.font_scale_combo.bind("<<ComboboxSelected>>", self.on_font_scale_changed)
        # 在线更新：手动检查新版本入口（启动时也会自动检查）
        ttk.Button(toolbar, text="检查更新",
                   command=lambda: self.check_for_updates(manual=True)).pack(
            side=tk.RIGHT, padx=(12, 2))
        
        self.help_icon = ttk.Label(toolbar, text="?", cursor="hand2",
                                   font=('Arial', 12, 'bold'), foreground='#666666')
        self.help_icon.pack(side=tk.RIGHT, padx=(10, 0))
        
        # ---------- 主体：三列（可用脚本 | 截图识别 | 执行队列） ----------
        body = ttk.Frame(root)
        body.grid(row=1, column=0, sticky="nsew")
        body.columnconfigure(0, weight=3, uniform="body")
        body.columnconfigure(1, weight=4, uniform="body")
        body.columnconfigure(2, weight=3, uniform="body")
        body.rowconfigure(0, weight=1)
        
        # ---- 左列：可用脚本 / 组 ----
        script_panel = ttk.LabelFrame(body, text="可用脚本 / 脚本组 / 混合组（双击执行）", padding=8)
        script_panel.grid(row=0, column=0, sticky="nsew", padx=(0, 6))
        script_panel.rowconfigure(0, weight=1)
        script_panel.columnconfigure(0, weight=1)
        
        self.script_list = tk.Listbox(script_panel, selectmode=tk.SINGLE,
                                      font=('微软雅黑', 10), bg='white',
                                      activestyle='none', exportselection=False)
        self.script_list.grid(row=0, column=0, sticky="nsew")
        script_scroll = ttk.Scrollbar(script_panel, orient=tk.VERTICAL,
                                      command=self.script_list.yview)
        script_scroll.grid(row=0, column=1, sticky="ns")
        self.script_list.config(yscrollcommand=script_scroll.set)
        
        script_controls = ttk.Frame(script_panel)
        script_controls.grid(row=1, column=0, columnspan=2, sticky="ew", pady=(6, 0))
        ttk.Button(script_controls, text="重命名", command=self.rename_script).pack(side=tk.LEFT, padx=2)
        ttk.Button(script_controls, text="删除", style='Warning.TButton',
                   command=self.delete_script).pack(side=tk.LEFT, padx=2)
        ttk.Button(script_controls, text="新建脚本组",
                   command=self.create_script_group_dialog).pack(side=tk.LEFT, padx=(10, 2))
        ttk.Button(script_controls, text="新建混合组",
                   command=self.create_mixed_group_dialog).pack(side=tk.LEFT, padx=2)
        ttk.Button(script_controls, text="组操作…",
                   command=self.open_group_manager_dialog).pack(side=tk.LEFT, padx=2)
        
        # ---- 中列：截图顺序识别点击（独占整列） ----
        screenshot_frame = ttk.LabelFrame(body, text="第二种操作模式：截图顺序识别点击", padding=8)
        screenshot_frame.grid(row=0, column=1, sticky="nsew", padx=6)
        screenshot_frame.columnconfigure(0, weight=1)
        screenshot_frame.rowconfigure(1, weight=1)

        # ---- 右列：执行队列（独占整列） ----
        queue_panel = ttk.LabelFrame(body, text="执行队列", padding=8)
        queue_panel.grid(row=0, column=2, sticky="nsew")
        queue_panel.rowconfigure(0, weight=1)
        queue_panel.columnconfigure(0, weight=1)
        
        self.queue_list = tk.Listbox(queue_panel, selectmode=tk.SINGLE,
                                     font=('微软雅黑', 10), bg='white',
                                     activestyle='none', exportselection=False)
        self.queue_list.grid(row=0, column=0, sticky="nsew")
        queue_scroll = ttk.Scrollbar(queue_panel, orient=tk.VERTICAL,
                                     command=self.queue_list.yview)
        queue_scroll.grid(row=0, column=1, sticky="ns")
        self.queue_list.config(yscrollcommand=queue_scroll.set)
        
        queue_controls = ttk.Frame(queue_panel)
        queue_controls.grid(row=1, column=0, columnspan=2, sticky="ew", pady=(6, 0))
        ttk.Button(queue_controls, text="添加选中脚本", style='Primary.TButton',
                   command=self.add_to_queue).pack(side=tk.LEFT, padx=2)
        ttk.Button(queue_controls, text="截图组入队",
                   command=self.add_screenshot_group_to_queue).pack(side=tk.LEFT, padx=2)
        ttk.Button(queue_controls, text="移除", style='Warning.TButton',
                   command=self.remove_from_queue).pack(side=tk.RIGHT, padx=2)
        ttk.Button(queue_controls, text="清空", style='Warning.TButton',
                   command=self.clear_queue).pack(side=tk.RIGHT, padx=2)
        
        group_bar = ttk.Frame(screenshot_frame)
        group_bar.grid(row=0, column=0, sticky="ew")
        ttk.Label(group_bar, text="截图组：").pack(side=tk.LEFT)
        self.screenshot_group_var = tk.StringVar(value=self.screenshot_engine.active_group_name)
        self.screenshot_group_combo = ttk.Combobox(
            group_bar, textvariable=self.screenshot_group_var,
            values=self.screenshot_engine.list_groups(), state="readonly", width=22)
        self.screenshot_group_combo.pack(side=tk.LEFT, padx=(0, 6))
        self.screenshot_group_combo.bind("<<ComboboxSelected>>", self.on_screenshot_group_changed)
        ttk.Button(group_bar, text="组管理…", command=self.open_screenshot_advanced_dialog).pack(side=tk.LEFT, padx=2)
        
        # 任务列表
        self.screenshot_task_list = tk.Listbox(screenshot_frame, height=5,
                                               font=('微软雅黑', 9), bg='white',
                                               activestyle='none', exportselection=False)
        self.screenshot_task_list.grid(row=1, column=0, sticky="nsew", pady=(6, 0))
        shot_scroll = ttk.Scrollbar(screenshot_frame, orient=tk.VERTICAL,
                                    command=self.screenshot_task_list.yview)
        shot_scroll.grid(row=1, column=1, sticky="ns", pady=(6, 0))
        self.screenshot_task_list.config(yscrollcommand=shot_scroll.set)
        self.screenshot_task_list.bind("<Double-Button-1>", self.edit_selected_screenshot_task)
        
        # 状态 + 按键触发状态（一行）
        status_line = ttk.Frame(screenshot_frame)
        status_line.grid(row=2, column=0, columnspan=2, sticky="ew", pady=(6, 0))
        ttk.Label(status_line, text="状态：").pack(side=tk.LEFT)
        ttk.Label(status_line, textvariable=self.screenshot_mode_status_var,
                  font=("微软雅黑", 9, "bold"), foreground="#0b6b3a").pack(side=tk.LEFT, padx=(0, 12))
        ttk.Label(status_line, text="按键触发：").pack(side=tk.LEFT)
        ttk.Label(status_line, textvariable=self.trigger_status_var,
                  foreground="#1f6fa8").pack(side=tk.LEFT)
        
        # 操作按钮（两行，避免挤成一长条）
        shot_ops = ttk.Frame(screenshot_frame)
        shot_ops.grid(row=3, column=0, columnspan=2, sticky="ew", pady=(6, 0))
        ttk.Button(shot_ops, text="添加截图", command=self.add_screenshot_task).pack(side=tk.LEFT, padx=2)
        ttk.Button(shot_ops, text="编辑操作", command=self.edit_screenshot_task).pack(side=tk.LEFT, padx=2)
        ttk.Button(shot_ops, text="更换截图", command=self.replace_screenshot_image).pack(side=tk.LEFT, padx=2)
        ttk.Button(shot_ops, text="添加条件分支", command=self.add_screenshot_branch_task).pack(side=tk.LEFT, padx=2)
        ttk.Button(shot_ops, text="上移", width=4,
                   command=self.move_screenshot_task_up).pack(side=tk.RIGHT, padx=2)
        ttk.Button(shot_ops, text="下移", width=4,
                   command=self.move_screenshot_task_down).pack(side=tk.RIGHT, padx=2)
        ttk.Button(shot_ops, text="删除", width=4, style='Warning.TButton',
                   command=self.remove_screenshot_task).pack(side=tk.RIGHT, padx=2)
        ttk.Button(shot_ops, text="清空", width=4, style='Warning.TButton',
                   command=self.clear_screenshot_tasks).pack(side=tk.RIGHT, padx=2)
        
        shot_run = ttk.Frame(screenshot_frame)
        shot_run.grid(row=4, column=0, columnspan=2, sticky="ew", pady=(6, 0))
        ttk.Button(shot_run, text="▶ 开始按顺序识别并点击", style='Primary.TButton',
                   command=self.start_screenshot_click_mode).pack(side=tk.LEFT, padx=2)
        ttk.Button(shot_run, text="■ 停止识别", style='Warning.TButton',
                   command=self.stop_screenshot_click_mode).pack(side=tk.LEFT, padx=2)
        ttk.Label(shot_run, text="本组循环：").pack(side=tk.LEFT, padx=(12, 0))
        self.screenshot_loop_var = tk.IntVar(
            value=self.screenshot_engine.get_active_group_loop())
        # 记住输入框里这个数字属于哪个组，避免切组后把上一组的数字写进新组
        self._loop_group_name = self.screenshot_engine.active_group_name
        self._loop_ui_loading = False
        self.screenshot_loop_spin = ttk.Spinbox(
            shot_run, from_=1, to=9999, width=6,
            textvariable=self.screenshot_loop_var,
            command=self._save_current_group_loop)
        self.screenshot_loop_spin.pack(side=tk.LEFT)
        self.screenshot_loop_spin.bind("<Return>", lambda e: self._save_current_group_loop())
        self.screenshot_loop_spin.bind("<FocusOut>", lambda e: self._save_current_group_loop())
        self._poll_group_ui_id = self.after(1000, self._poll_group_ui)
        ttk.Label(shot_run, text="次（只对当前选中的截图组生效，每组独立保存）").pack(side=tk.LEFT)
        ttk.Button(shot_run, text="入队单个任务",
                   command=self.add_single_screenshot_task_to_queue).pack(side=tk.RIGHT, padx=2)
        
        # ---------- 执行日志（占据剩余空间，不再被挤小） ----------
        log_panel = ttk.LabelFrame(root, text="执行日志", padding=8)
        log_panel.grid(row=2, column=0, sticky="nsew", pady=(8, 0))
        log_panel.rowconfigure(0, weight=1)
        log_panel.columnconfigure(0, weight=1)
        
        self.log_text = tk.Text(log_panel, height=8, font=('微软雅黑', 9),
                                bg='white', wrap=tk.WORD, state=tk.DISABLED)
        self.log_text.grid(row=0, column=0, sticky="nsew")
        log_scroll = ttk.Scrollbar(log_panel, orient=tk.VERTICAL, command=self.log_text.yview)
        log_scroll.grid(row=0, column=1, sticky="ns")
        self.log_text.configure(yscrollcommand=log_scroll.set)
        # 日志高亮配色：时间戳灰、成功绿、失败红、警告橙、步骤蓝、关键操作紫
        self.log_text.tag_configure("ts", foreground="#8c8c8c")
        self.log_text.tag_configure("msg", foreground="#222222")
        self.log_text.tag_configure("ok", foreground="#0b6b3a",
                                    font=("微软雅黑", 9, "bold"))
        self.log_text.tag_configure("err", foreground="#c0392b", background="#fdeceb",
                                    font=("微软雅黑", 9, "bold"))
        self.log_text.tag_configure("warn", foreground="#a35b00",
                                    font=("微软雅黑", 9, "bold"))
        self.log_text.tag_configure("step", foreground="#1f6fa8")
        self.log_text.tag_configure("key", foreground="#6a1b9a",
                                    font=("微软雅黑", 9, "bold"))
        
        # ---------- 底部：进度 + 执行控制 ----------
        bottom_panel = ttk.Frame(root)
        bottom_panel.grid(row=3, column=0, sticky="ew", pady=(8, 0))
        
        progress_row = ttk.Frame(bottom_panel)
        progress_row.pack(fill=tk.X, pady=(0, 6))
        self.progress = ttk.Progressbar(progress_row, orient=tk.HORIZONTAL,
                                        mode='determinate', maximum=100)
        self.progress.pack(side=tk.LEFT, fill=tk.X, expand=True)
        self.progress_label = ttk.Label(progress_row, text="就绪", width=20, anchor="e")
        self.progress_label.pack(side=tk.RIGHT, padx=(8, 0))
        
        exec_controls = ttk.Frame(bottom_panel)
        exec_controls.pack(fill=tk.X)
        ttk.Button(exec_controls, text="▶ 开始执行", style='Primary.TButton',
                   command=self.start_execution).pack(side=tk.LEFT, padx=2)
        ttk.Button(exec_controls, text="■ 停止", style='Warning.TButton',
                   command=self.stop_execution).pack(side=tk.LEFT, padx=2)
        ttk.Button(exec_controls, text="⏸ 暂停",
                   command=self.safe_pause_execution).pack(side=tk.LEFT, padx=2)
        ttk.Button(exec_controls, text="▶ 继续",
                   command=self.safe_resume_execution).pack(side=tk.LEFT, padx=2)
        
        settings_frame = ttk.Frame(exec_controls)
        settings_frame.pack(side=tk.RIGHT)
        ttk.Label(settings_frame, text="速度倍数:").pack(side=tk.LEFT)
        self.speed_combobox = ttk.Combobox(settings_frame, textvariable=self.speed_var,
                                           values=list(range(1, 11)), width=4)
        self.speed_combobox.pack(side=tk.LEFT, padx=5)
        ttk.Checkbutton(settings_frame, text="自动继续", variable=self.auto_continue_var).pack(side=tk.LEFT)
        
        # ---------- 状态栏 ----------
        status_bar = ttk.Frame(self, relief=tk.SUNKEN)
        status_bar.pack(side=tk.BOTTOM, fill=tk.X)
        self.status_label = ttk.Label(status_bar, text="就绪", anchor=tk.W)
        self.status_label.pack(side=tk.LEFT, padx=5)
        
        # ---------- 事件绑定 ----------
        self.script_list.bind('<Double-Button-1>', self.on_script_double_click)
        self.queue_list.bind('<ButtonPress-1>', self.on_drag_start)
        self.queue_list.bind('<B1-Motion>', self.on_drag_motion)
        self.queue_list.bind('<ButtonRelease-1>', self.on_drag_end)
        
        self.refresh_script_list()
        self.refresh_screenshot_task_list()

    # 兼容旧代码：部分逻辑会调用此方法显示提示
    def show_ui_hint(self, text):
        if hasattr(self, "status_label"):
            self.status_label.config(text=text)

    # ---------- 二次打开的窗口 ----------
    def open_group_manager_dialog(self):
        """脚本组 / 混合组管理（从主界面剥离的次要操作）"""
        win = getattr(self, "group_manager_dialog", None)
        try:
            if win is not None and win.winfo_exists():
                win.deiconify()
                win.lift()
                return
        except Exception:
            pass
        
        dialog = tk.Toplevel(self)
        dialog.title("脚本组 / 混合组管理")
        dialog.geometry("560x330")
        _center_window(dialog, self)
        dialog.resizable(False, False)
        dialog.transient(self)
        self._set_window_icon(dialog)
        self.group_manager_dialog = dialog
        
        ttk.Label(dialog, text="操作对象：左侧“可用脚本”列表里当前选中的组",
                  foreground="gray").pack(anchor="w", padx=14, pady=(12, 6))
        
        script_frame = ttk.LabelFrame(dialog, text="脚本组", padding=10)
        script_frame.pack(fill=tk.X, padx=12, pady=4)
        srow = ttk.Frame(script_frame)
        srow.pack(fill=tk.X)
        ttk.Button(srow, text="新建脚本组", command=self.create_script_group_dialog).pack(side=tk.LEFT, padx=2)
        ttk.Button(srow, text="编辑", command=self.edit_selected_script_group).pack(side=tk.LEFT, padx=2)
        ttk.Button(srow, text="入队", style="Primary.TButton",
                   command=self.add_selected_group_to_queue).pack(side=tk.LEFT, padx=2)
        ttk.Button(srow, text="删除", style="Warning.TButton",
                   command=self.delete_selected_script_group).pack(side=tk.LEFT, padx=2)
        
        mixed_frame = ttk.LabelFrame(dialog, text="混合组", padding=10)
        mixed_frame.pack(fill=tk.X, padx=12, pady=4)
        mrow = ttk.Frame(mixed_frame)
        mrow.pack(fill=tk.X)
        ttk.Button(mrow, text="新建混合组", command=self.create_mixed_group_dialog).pack(side=tk.LEFT, padx=2)
        ttk.Button(mrow, text="编辑", command=self.edit_mixed_group).pack(side=tk.LEFT, padx=2)
        ttk.Button(mrow, text="入队", style="Primary.TButton",
                   command=self.add_mixed_group_to_queue).pack(side=tk.LEFT, padx=2)
        ttk.Button(mrow, text="删除", style="Warning.TButton",
                   command=self.delete_mixed_group).pack(side=tk.LEFT, padx=2)
        
        ttk.Button(dialog, text="关闭", command=dialog.destroy).pack(pady=12)
    
    def open_screenshot_advanced_dialog(self):
        """截图识别高级设置：组管理 + 按键触发 + 防死机超时"""
        win = getattr(self, "screenshot_advanced_dialog", None)
        try:
            if win is not None and win.winfo_exists():
                win.deiconify()
                win.lift()
                return
        except Exception:
            pass
        
        dialog = tk.Toplevel(self)
        dialog.title("截图识别高级设置")
        dialog.geometry("620x660")
        _center_window(dialog, self)
        dialog.transient(self)
        self._set_window_icon(dialog)
        self.screenshot_advanced_dialog = dialog
        
        # 截图组管理
        group_frame = ttk.LabelFrame(dialog, text="截图组管理", padding=10)
        group_frame.pack(fill=tk.X, padx=12, pady=(12, 6))
        ttk.Label(group_frame, text="当前组：").pack(side=tk.LEFT)
        ttk.Label(group_frame, textvariable=self.screenshot_group_var,
                  font=("微软雅黑", 9, "bold")).pack(side=tk.LEFT, padx=(0, 10))
        ttk.Button(group_frame, text="新增组", command=self.add_screenshot_group).pack(side=tk.LEFT, padx=2)
        ttk.Button(group_frame, text="重命名", command=self.rename_screenshot_group).pack(side=tk.LEFT, padx=2)
        ttk.Button(group_frame, text="复制组", command=self.duplicate_screenshot_group).pack(side=tk.LEFT, padx=2)
        ttk.Button(group_frame, text="删除组", style="Warning.TButton",
                   command=self.delete_screenshot_group).pack(side=tk.LEFT, padx=2)
        
        # 按键触发
        trigger_frame = ttk.LabelFrame(dialog, text="按键触发", padding=10)
        trigger_frame.pack(fill=tk.X, padx=12, pady=6)
        trow = ttk.Frame(trigger_frame)
        trow.pack(fill=tk.X)
        ttk.Label(trow, text="触发按键：").pack(side=tk.LEFT)
        trigger_combo = ttk.Combobox(
            trow, textvariable=self.trigger_key_var, width=16,
            values=["ctrl+alt+1", "ctrl+alt+2", "ctrl+alt+3", "ctrl+shift+f9",
                    "f8", "f9", "enter", "ctrl+enter"])
        trigger_combo.pack(side=tk.LEFT, padx=(0, 6))
        btn_text = "停用按键触发" if getattr(self, "trigger_enabled", False) else "启用按键触发"
        self.trigger_toggle_btn = ttk.Button(trow, text=btn_text, command=self.toggle_trigger_key)
        self.trigger_toggle_btn.pack(side=tk.LEFT, padx=2)
        ttk.Label(trigger_frame, textvariable=self.trigger_status_var,
                  foreground="#1f6fa8").pack(anchor="w", pady=(6, 0))
        ttk.Label(trigger_frame,
                  text="按一次设定键，当前截图组立刻从第一个任务重新执行；软件自身发出的按键不会误触发。\n"
                       "单个按键（如 enter）在任何地方按下都会触发，建议使用组合键。",
                  foreground="gray", justify=tk.LEFT).pack(anchor="w", pady=(4, 0))
        
        # 防死机超时
        timeout_frame = ttk.LabelFrame(dialog, text="防死机保护", padding=10)
        timeout_frame.pack(fill=tk.X, padx=12, pady=6)
        orow = ttk.Frame(timeout_frame)
        orow.pack(fill=tk.X)
        ttk.Label(orow, text="单步连续").pack(side=tk.LEFT)
        ttk.Spinbox(orow, from_=0, to=120, width=5,
                    textvariable=self.screenshot_timeout_var).pack(side=tk.LEFT, padx=4)
        ttk.Label(orow, text="分钟未识别成功则自动停止当前任务（0 = 关闭）").pack(side=tk.LEFT)
        ttk.Button(orow, text="保存", command=self._apply_screenshot_timeout_from_ui).pack(side=tk.LEFT, padx=8)
        srow = ttk.Frame(timeout_frame)
        srow.pack(fill=tk.X, pady=(6, 0))
        ttk.Label(srow, text="连续").pack(side=tk.LEFT)
        ttk.Spinbox(srow, from_=0, to=999, width=5,
                    textvariable=self.screenshot_skip_streak_var).pack(side=tk.LEFT, padx=4)
        ttk.Label(srow, text="个分支节点超时未命中则自动停止（0 = 关闭；配合命中目标可实现“点够 N 个就停”）").pack(side=tk.LEFT)
        ttk.Button(srow, text="保存", command=self._apply_skip_streak_from_ui).pack(side=tk.LEFT, padx=8)

        # 拟人化输入（随机抖动）
        jitter_frame = ttk.LabelFrame(dialog, text="拟人化输入（随机抖动，默认关闭）", padding=10)
        jitter_frame.pack(fill=tk.X, padx=12, pady=6)
        j0 = ttk.Frame(jitter_frame)
        j0.pack(fill=tk.X)
        ttk.Checkbutton(j0, text="启用随机抖动",
                        variable=self.jitter_enabled_var).pack(side=tk.LEFT)
        j1 = ttk.Frame(jitter_frame)
        j1.pack(fill=tk.X, pady=(6, 0))
        ttk.Label(j1, text="点击位置偏移 ±").pack(side=tk.LEFT)
        ttk.Spinbox(j1, from_=0, to=20, width=5,
                    textvariable=self.jitter_px_var).pack(side=tk.LEFT, padx=4)
        ttk.Label(j1, text="像素").pack(side=tk.LEFT)
        ttk.Label(j1, text="  等待抖动 ±").pack(side=tk.LEFT)
        ttk.Spinbox(j1, from_=0, to=3000, width=7,
                    textvariable=self.jitter_delay_var).pack(side=tk.LEFT, padx=4)
        ttk.Label(j1, text="毫秒").pack(side=tk.LEFT)
        j2 = ttk.Frame(jitter_frame)
        j2.pack(fill=tk.X, pady=(6, 0))
        ttk.Label(j2, text="按压缩放基准 ").pack(side=tk.LEFT)
        ttk.Spinbox(j2, from_=0, to=500, width=6,
                    textvariable=self.jitter_press_var).pack(side=tk.LEFT, padx=4)
        ttk.Label(j2, text="毫秒  鼠标分段 ").pack(side=tk.LEFT)
        ttk.Spinbox(j2, from_=0, to=12, width=5,
                    textvariable=self.jitter_move_var).pack(side=tk.LEFT, padx=4)
        ttk.Label(j2, text="步（0=不分段）").pack(side=tk.LEFT)
        ttk.Label(jitter_frame,
                  text="开启后：点击位置在目标内小幅随机、每次等待带随机快慢、鼠标可分段移动，\n"
                       "让操作节奏更接近真人。仅改变输入表现，不读取游戏数据；不能保证绕过任何反作弊检测。",
                  foreground="gray", justify=tk.LEFT).pack(anchor="w", pady=(6, 0))
        ttk.Button(jitter_frame, text="保存拟人化设置",
                   command=self._apply_jitter_from_ui).pack(anchor="w", pady=(8, 0))

        # 保持唤醒（防空闲自动锁屏）
        awake_frame = ttk.LabelFrame(dialog, text="保持唤醒（防止空闲自动锁屏）", padding=10)
        awake_frame.pack(fill=tk.X, padx=12, pady=6)
        awake_var = tk.BooleanVar(value=self.keep_awake_enabled)
        ttk.Checkbutton(awake_frame, text="任务运行时保持电脑唤醒（默认开启）",
                        variable=awake_var).pack(anchor="w")
        ttk.Label(awake_frame,
                  text="开启后：只要有任务在跑，电脑就不会因空闲而息屏/睡眠/自动锁屏，\n"
                       "避免回来发现任务卡在锁屏界面。任务结束后自动恢复系统原设置。\n"
                       "注意：手动按 Win+L 的真正锁屏无法绕过（系统安全限制）。",
                  foreground="gray", justify=tk.LEFT).pack(anchor="w", pady=(6, 0))
        ttk.Button(awake_frame, text="保存保持唤醒设置",
                   command=lambda: self.set_keep_awake_enabled(awake_var.get())
                   ).pack(anchor="w", pady=(8, 0))

        ttk.Button(dialog, text="关闭", command=dialog.destroy).pack(pady=12)
    def show_group_notice_dialog(self, group_name, notice):
        # 检测主窗口是否最小化
        was_iconic = self.wm_state() == 'iconic'
        
        # 如果最小化，先恢复并透明化，以便弹窗可见
        if was_iconic:
            self.deiconify()
            self.attributes('-alpha', 0.0)  # 完全透明
            self.update()  # 确保窗口状态更新
        
        dialog = tk.Toplevel(self)
        self._set_window_icon(dialog)
        dialog.title(f"执行脚本组前提醒 - {group_name}")
        dialog.geometry("520x360")
        _center_window(dialog, self)
        dialog.transient(self)
        dialog.grab_set()
        dialog.attributes('-topmost', True)
        
        ttk.Label(
            dialog,
            text=f"即将执行脚本组：{group_name}",
            font=("微软雅黑", 11, "bold")
        ).pack(pady=10)
        
        text = tk.Text(dialog, height=10, width=60)
        text.pack(padx=10, pady=5)
        text.insert(tk.END, notice or "无提醒内容")
        text.configure(state=tk.DISABLED)
        
        result = {"ok": False}
        
        def confirm():
            result["ok"] = True
            dialog.destroy()
        
        def cancel():
            result["ok"] = False
            dialog.destroy()
        
        btns = ttk.Frame(dialog)
        btns.pack(pady=10)
        
        ttk.Button(btns, text="我已确认，开始执行", style="Primary.TButton", command=confirm).pack(side=tk.LEFT, padx=5)
        ttk.Button(btns, text="取消", command=cancel).pack(side=tk.LEFT, padx=5)
        
        dialog.focus_force()
        self.wait_window(dialog)
        
        # 关闭对话框后，如果之前最小化，则恢复透明度并重新最小化
        if was_iconic:
            self.attributes('-alpha', 1.0)
            self.iconify()
        
        return result["ok"]
    
    def _set_window_icon(self, window):
        """为窗口设置图标"""
        try:
            if self.icon_path:
                window.iconbitmap(self.icon_path)
                # 对于某些系统，还需要设置PhotImage
                try:
                    window.tk.call('wm', 'iconphoto', window._w, tk.PhotoImage(file=self.icon_path))
                except:
                    pass
        except Exception as e:
            print(f"无法加载图标: {e}")
    
    # 新增重新执行相关方法
    def safe_restart_execution(self):
        """线程安全的重新执行方法"""
        self.after(0, self.restart_execution)
    
    # 修改 restart_execution 方法
    def restart_execution(self):
        """完全重启执行流程"""
        self.log_message("正在重新初始化执行环境...")
        
        # 完全停止当前执行
        self.stop_execution()
        
        # 确保队列状态正确
        if not self.current_queue:
            self.log_message("错误：队列为空，无法执行")
            return
        
        # 重置计数器
        self.current_script_index = 0
        self.processed_events = 0
        self.total_events = self.calculate_total_events()
        
        # 重置进度条
        self.update_progress(0, f"(0/{self.total_events})" if self.total_events else "")
        
        self.status_label.config(text="准备执行")
        
        # 开始新执行
        self.start_execution()
    
    def on_drag_start(self, event):
        """开始拖动事件处理"""
        index = self.queue_list.nearest(event.y)
        if index >= 0:
            self.drag_data['item'] = self.queue_list.get(index)
            self.drag_data['index'] = index
            self.queue_list.select_set(index)
    
    def on_drag_motion(self, event):
        """拖动过程中处理"""
        if self.drag_data['item'] is None:
            return
        # 添加边界限制
        if event.y < 0:
            current_index = 0
        elif event.y > self.queue_list.winfo_height():
            current_index = self.queue_list.size() - 1
        else:
            current_index = self.queue_list.nearest(event.y)
        
        current_index = self.queue_list.nearest(event.y)
        if current_index < 0:
            return
        
        # 当拖动到新位置时交换项目
        if current_index != self.drag_data['index']:
            # 更新列表显示
            self.queue_list.delete(self.drag_data['index'])
            self.queue_list.insert(current_index, self.drag_data['item'])
            
            # 更新数据存储
            item = self.current_queue.pop(self.drag_data['index'])
            self.current_queue.insert(current_index, item)
            
            # 更新当前拖动索引
            self.drag_data['index'] = current_index
            self.queue_list.select_set(current_index)
    
    def on_drag_end(self, event):
        """结束拖动事件处理"""
        self.drag_data['item'] = None
        self.drag_data['index'] = None
    
    def on_script_double_click(self, event):
        selected = self.script_list.curselection()
        if not selected:
            return
        
        text = self.script_list.get(selected[0])
        
        # 处理脚本组
        if "[脚本组]" in text:
            group_name = text.replace("▶ [脚本组]", "").replace("▼ [脚本组]", "").strip()
            if group_name in self.expanded_groups:
                self.expanded_groups.remove(group_name)
            else:
                self.expanded_groups.add(group_name)
            self.refresh_script_list()
            return
        
        # 处理混合组
        if "[混合组]" in text:
            group_name = text.replace("▶ [混合组]", "").replace("▼ [混合组]", "").strip()
            if group_name in self.expanded_groups:
                self.expanded_groups.remove(group_name)
            else:
                self.expanded_groups.add(group_name)
            self.refresh_script_list()
            return
        
        # 如果是脚本（以 └ 开头或普通脚本名），则执行添加队列逻辑
        if text.strip().startswith("└"):
            return  # 双击子项不处理，或可忽略
        
        # 普通脚本双击添加队列
        script_name = text.strip()
        repeat = simpledialog.askinteger(
            "重复次数",
            f"请输入脚本 '{script_name}' 的重复次数(1-99):",
            minvalue=1,
            maxvalue=99,
            initialvalue=1
        )
        if repeat and repeat > 0:
            img_path = self.script_manager.get_image_path(script_name) or "无图片"
            self.current_queue.append({
                "type":      "script",
                "name":      script_name,
                "repeat":    repeat,
                "img_path":  img_path,
                "threshold": 0.5
            })
            self.queue_list.insert(tk.END, f"{script_name} (x{repeat})")
            self.log_message(f"已添加脚本到队列: {script_name} x{repeat}")
    
    def toggle_auto_continue(self):
        """切换自动继续状态"""
        state = "启用" if self.auto_continue_var.get() else "关闭"
        self.log_message(f"自动继续功能已{state}")
    
    def refresh_script_list(self):
        search_term = self.search_entry.get().strip().lower()
        if search_term == "输入脚本名称搜索...":
            search_term = ""
        
        self.script_list.delete(0, tk.END)
        
        all_groups = self.script_group_manager.list_groups()
        all_scripts = self.script_manager.list_scripts()
        all_mixed = self.mixed_group_manager.list_groups()
        
        # ---------- 收集所有已归入脚本组的脚本名（兼容新旧格式） ----------
        grouped_scripts = set()
        for group_name in all_groups:
            try:
                group = self.script_group_manager.load_group(group_name)
                for script_item in group.get("scripts", []):
                    if isinstance(script_item, dict):
                        grouped_scripts.add(script_item.get("name"))
                    else:
                        grouped_scripts.add(script_item)
            except:
                pass
        # ----------------------------------------------------------------
        
        # 1. 显示脚本组（始终显示组名）
        for group_name in all_groups:
            # 搜索过滤：组名或组内脚本匹配时才显示组名
            show_group = True
            if search_term:
                # 检查组名是否匹配
                if search_term in group_name.lower():
                    show_group = True
                else:
                    # 检查组内是否有匹配的脚本
                    try:
                        group = self.script_group_manager.load_group(group_name)
                        has_match = any(
                            search_term in (s.get("name") if isinstance(s, dict) else s).lower()
                            for s in group.get("scripts", [])
                        )
                        show_group = has_match
                    except:
                        show_group = False
            if not show_group:
                continue
            
            prefix = "▼" if group_name in self.expanded_groups else "▶"
            self.script_list.insert(tk.END, f"{prefix} [脚本组] {group_name}")
            
            # 如果组已展开，则显示组内脚本
            if group_name in self.expanded_groups:
                try:
                    group = self.script_group_manager.load_group(group_name)
                    for script_item in group.get("scripts", []):
                        script_name = script_item.get("name") if isinstance(script_item, dict) else script_item
                        if not search_term or search_term in script_name.lower():
                            self.script_list.insert(tk.END, f"    └ {script_name}")
                except:
                    pass
        
        # 2. 显示混合组（独立循环，不受脚本组数量影响）
        for group_name in all_mixed:
            show_group = True
            if search_term:
                if search_term in group_name.lower():
                    show_group = True
                else:
                    # 检查组内步骤是否有匹配
                    try:
                        group = self.mixed_group_manager.load_group(group_name)
                        has_match = False
                        for step in group.get("steps", []):
                            step_type = step.get("type")
                            if step_type == "script":
                                if search_term in step.get("name", "").lower():
                                    has_match = True
                                    break
                            elif step_type == "script_group":
                                if search_term in step.get("name", "").lower():
                                    has_match = True
                                    break
                            elif step_type == "screenshot_group":
                                if search_term in step.get("name", "").lower():
                                    has_match = True
                                    break
                            elif step_type == "screenshot_task":
                                if search_term in step.get("display", "").lower():
                                    has_match = True
                                    break
                        show_group = has_match
                    except:
                        show_group = False
            if not show_group:
                continue
            
            prefix = "▼" if group_name in self.expanded_groups else "▶"
            self.script_list.insert(tk.END, f"{prefix} [混合组] {group_name}")
            
            if group_name in self.expanded_groups:
                try:
                    group = self.mixed_group_manager.load_group(group_name)
                    steps = group.get("steps", [])
                    for idx, step in enumerate(steps, 1):
                        step_type = step.get("type", "unknown")
                        if step_type == "script":
                            desc = f"脚本: {step.get('name', '')}"
                        elif step_type == "script_group":
                            desc = f"脚本组: {step.get('name', '')}"
                        elif step_type == "screenshot_group":
                            desc = f"截图组: {step.get('name', '')}"
                        elif step_type == "screenshot_task":
                            task_name = step.get("display", f"任务{step.get('task_index', 0) + 1}")
                            desc = f"截图任务: {task_name} (组:{step.get('group_name', '')})"
                        else:
                            desc = f"步骤{idx}: 未知类型"
                        if not search_term or search_term in desc.lower():
                            self.script_list.insert(tk.END, f"    └ {idx}. {desc}")
                except Exception:
                    pass
        
        # 3. 遍历单独的脚本，跳过已归入组的脚本
        for script in all_scripts:
            if script in grouped_scripts:
                continue
            if search_term and search_term not in script.lower():
                continue
            self.script_list.insert(tk.END, script)
    
    def update_progress(self, value, detail=""):
        """通用进度更新：value 取 0-100，自动夹紧并显示百分比与进度明细"""
        
        def safe_update():
            try:
                v = float(value)
            except Exception:
                v = 0.0
            v = max(0.0, min(100.0, v))
            try:
                self.progress['value'] = v
                if hasattr(self, "progress_label"):
                    text = f"{v:.0f}%"
                    if detail:
                        text += f" {detail}"
                    self.progress_label.config(text=text)
            except Exception:
                pass
        
        self.after(0, safe_update)
    
    def setup_hotkeys(self):
        """设置全局热键"""
        try:
            from pynput import keyboard
            self.hotkey_listener = keyboard.GlobalHotKeys({
                '<ctrl>+<alt>+<f1>':  self.safe_restart_execution,
                '<ctrl>+<alt>+<f7>':  self.safe_pause_execution,
                '<ctrl>+<alt>+<f8>':  self.safe_resume_execution,
                '<ctrl>+<alt>+<f9>':  self.safe_toggle_recording,
                '<ctrl>+<alt>+<f10>': self.safe_stop_recording,
                '<ctrl>+<alt>+<f11>': self.safe_start_execution,
                '<ctrl>+<alt>+<f12>': self.safe_stop_execution
            })
            self.hotkey_listener.start()
        except Exception as e:
            self.log_message(f"热键初始化失败: {str(e)}")
    
    # 新增暂停/继续方法
    def safe_pause_execution(self):
        self.log_message("暂停执行")
        self.after(0, self.pause_execution)
    
    def safe_resume_execution(self):
        self.log_message("继续执行")
        self.after(0, self.resume_execution)
    
    def pause_execution(self):
        if self.player.is_playing:
            self.player.pause_execution()
            self.status_label.config(text="已暂停")
            self.log_message("执行已暂停")
    
    def resume_execution(self):
        if self.queue_paused:  # 处理队列暂停的情况
            self.queue_paused = False
            self.process_next_script()
            self.log_message("继续执行队列")
        elif self.player.is_playing and self.player.paused:
            self.player.resume_execution()
            self.status_label.config(text="执行中...")
            self.log_message("执行已继续")
    
    def process_next_script(self):
        try:
            if self.active_group_session:
                group_name = self.active_group_session.get("name")
                has_group = any(
                    isinstance(item, dict) and item.get("type") == "group" and item.get("name") == group_name
                    for item in self.current_queue
                )
                if not has_group:
                    self.active_group_session = None
                    self.log_message("检测到脚本组会话已过期，已重置")
            
            if not self.current_queue:
                self.log_message("执行队列为空")
                return
            
            if self.current_script_index >= len(self.current_queue):
                self.current_script_index = 0
            
            item = self.current_queue[self.current_script_index]
            
            if isinstance(item, dict):
                item_type = item.get("type")
                if item_type == "group":
                    self.process_script_group(item)
                elif item_type == "screenshot_group":
                    self.process_screenshot_group(item)
                elif item_type == "screenshot_task":
                    self.process_screenshot_task(item)
                elif item_type == "mixed_group":
                    self.process_mixed_group(item)
                else:
                    self.process_normal_script_item(item)
            else:
                self.process_normal_script_item(item)
        
        except Exception as e:
            self.log_message(f"执行队列出错：{str(e)}")
    
    def process_screenshot_group(self, item):
        """执行截图流程组（阻塞直到完成或停止）"""
        self._signal_task_activity()
        group_name = item.get("name")
        if not group_name:
            self.log_message("截图组名称为空")
            return
        
        # 切换到指定截图组
        if not self.screenshot_engine.set_active_group(group_name):
            self.log_message(f"切换截图组失败：{group_name}")
            return
        
        tasks = self.screenshot_engine.tasks
        if not tasks:
            self.log_message(f"截图组 {group_name} 为空，跳过")
            self.current_script_index += 1
            self.continue_or_finish()
            return
        
        self.log_message(f"开始执行截图流程组：{group_name}，共 {len(tasks)} 个任务")
        # 启动截图引擎（非阻塞）
        self.screenshot_engine.start()
        
        # 等待引擎执行完毕，同时检查停止标志
        while self.screenshot_engine.running:
            if self.player.should_stop:
                self.log_message("用户停止，正在终止截图流程...")
                self.screenshot_engine.stop(log=False)
                break
            time.sleep(0.1)
        
        # 如果正常完成，继续队列
        if not self.player.should_stop:
            self.log_message(f"截图流程组 {group_name} 执行完成")
        else:
            self.log_message(f"截图流程组 {group_name} 被中断")
        
        # 继续下一个队列项
        self.current_script_index += 1
        self.continue_or_finish()
    
    def continue_or_finish(self):
        """检查队列是否还有剩余，并决定继续或结束"""
        if self.auto_continue_var.get() and self.current_script_index < len(self.current_queue):
            self.process_next_script()
        elif self.current_script_index >= len(self.current_queue):
            self.log_message("✅ 队列执行完成")
            self.show_completion_dialog()
        # 如果未开启自动继续，则暂停等待用户手动继续（通过 F11）
        else:
            self.queue_paused = True
            self.log_message("队列已暂停，按 Ctrl+Alt+F11 继续执行下一个任务")
    
    def process_normal_script_item(self, item):
        try:
            if isinstance(item, dict):
                script_name = item.get("name")
                repeat = int(item.get("repeat", 1))
            else:
                script_name, repeat, img_path, threshold = item
            
            self.log_message(f"执行脚本：{script_name} x{repeat}")
            
            events = self.script_manager.load_script(script_name)
            
            self.player.current_script = script_name
            self.player.play_events(
                events,
                speed=max(1, int(self.speed_var.get())),
                repeat=max(1, int(repeat)),
                progress_callback=lambda inc: self.update_total_progress(inc)
            )
            
            self.log_message(f"脚本执行完成：{script_name}")
            
            self.current_script_index += 1
            
            if self.auto_continue_var.get() and self.current_script_index < len(self.current_queue):
                self.process_next_script()
            elif self.current_script_index >= len(self.current_queue):
                self.log_message("✅ 队列执行完成")
                self.show_completion_dialog()
        
        except Exception as e:
            self.log_message(f"执行脚本失败：{str(e)}")
    
    def process_script_group(self, item):
        group_name = item.get("name")
        try:
            group = self.script_group_manager.load_group(group_name)
            scripts = group.get("scripts", [])
            notice = group.get("notice", "")
            
            if not scripts:
                self.log_message(f"脚本组为空：{group_name}")
                return
            
            # 首次执行该组时显示组级别提醒
            if not self.active_group_session or self.active_group_session.get("name") != group_name:
                ok = self.show_group_notice_dialog(group_name, notice)
                if not ok:
                    self.log_message(f"用户取消执行脚本组：{group_name}")
                    return
                self.active_group_session = {
                    "name":    group_name,
                    "scripts": scripts,
                    "index":   0
                }
            
            session = self.active_group_session
            
            while session["index"] < len(session["scripts"]):
                script_item = session["scripts"][session["index"]]
                script_name = script_item.get("name")
                script_notice = script_item.get("notice", "")
                
                # 显示当前脚本的前置提醒（如果有）
                action = "confirm"  # 默认执行
                if script_notice:
                    action = self.show_script_notice_dialog(script_name, script_notice)
                
                # 处理动作
                if action == "confirm":
                    # 执行当前脚本
                    self.log_message(
                        f"执行脚本组 [{group_name}] 第 {session['index'] + 1}/{len(session['scripts'])} 个脚本：{script_name}")
                    events = self.script_manager.load_script(script_name)
                    self.player.current_script = script_name
                    self.player.play_events(
                        events,
                        speed=max(1, int(self.speed_var.get())),
                        repeat=1,
                        progress_callback=lambda inc: self.update_total_progress(inc)
                    )
                    self.log_message(f"脚本组内脚本执行完成：{script_name}")
                    # 执行完成后索引+1
                    session["index"] += 1
                
                elif action == "skip":
                    # 跳过当前脚本，索引+1
                    self.log_message(f"用户跳过脚本：{script_name}")
                    session["index"] += 1
                    # 如果自动继续，则继续循环；否则暂停等待
                    if not self.auto_continue_var.get():
                        if session["index"] < len(session["scripts"]):
                            self.log_message("脚本组已暂停，按 Ctrl+Alt+F11 继续执行下一个脚本")
                            return
                        else:
                            break
                
                else:  # cancel
                    # 用户选择停止执行，终止整个脚本组
                    self.log_message(f"用户停止执行脚本组：{group_name}")
                    self.active_group_session = None
                    self.current_script_index += 1  # 跳过该组，继续队列下一项（或结束队列）
                    if self.current_script_index < len(self.current_queue):
                        self.process_next_script()
                    else:
                        self.log_message("✅ 队列执行完成")
                        self.show_completion_dialog()
                    return
                
                # 手动继续模式：执行完或跳过脚本后，若还有后续，暂停等待
                if not self.auto_continue_var.get() and session["index"] < len(session["scripts"]):
                    self.log_message("脚本组已暂停，按 Ctrl+Alt+F11 继续执行下一个脚本")
                    return
            
            # 组内所有脚本执行完成
            self.log_message(f"✅ 脚本组执行完成：{group_name}")
            self.active_group_session = None
            self.current_script_index += 1
            if self.auto_continue_var.get() and self.current_script_index < len(self.current_queue):
                self.process_next_script()
            elif self.current_script_index >= len(self.current_queue):
                self.log_message("✅ 队列执行完成")
                self.show_completion_dialog()
        except Exception as e:
            self.log_message(f"执行脚本组失败：{group_name} - {str(e)}")
    
    def process_mixed_group(self, item):
        """执行混合组（按步骤顺序执行）"""
        group_name = item.get("name")
        if not group_name:
            self.log_message("混合组名称为空")
            self.current_script_index += 1
            self.continue_or_finish()
            return
        
        try:
            group = self.mixed_group_manager.load_group(group_name)
            steps = group.get("steps", [])
            notice = group.get("notice", "")
            
            if not steps:
                self.log_message(f"混合组为空：{group_name}")
                self.current_script_index += 1
                self.continue_or_finish()
                return
            
            # 用局部变量取当前会话，避免对 None 调用 .get
            session = self._mixed_group_session
            if session is None or session.get("name") != group_name:
                ok = self.show_group_notice_dialog(group_name, notice)
                if not ok:
                    self.log_message(f"用户取消执行混合组：{group_name}")
                    self._mixed_group_session = None
                    self.current_script_index += 1
                    self.continue_or_finish()
                    return
                session = {
                    "name":  group_name,
                    "steps": steps,
                    "index": 0
                }
                self._mixed_group_session = session
            
            while session["index"] < len(session["steps"]):
                step = session["steps"][session["index"]]
                success, auto_continue = self._execute_mixed_step(
                    step, group_name, session["index"] + 1, len(steps)
                )
                if not success:
                    self.log_message(f"混合组 {group_name} 执行中断")
                    self._mixed_group_session = None
                    self.current_script_index += 1
                    self.continue_or_finish()
                    return
                
                # 步骤设置为手动继续，则暂停
                if not auto_continue and session["index"] < len(session["steps"]) - 1:
                    self.log_message("混合组当前步骤设置为手动继续，已暂停")
                    self.queue_paused = True
                    return
                
                session["index"] += 1
                
                # 未开启全局自动继续，且还有后续步骤，则暂停等待
                if not self.auto_continue_var.get() and session["index"] < len(session["steps"]):
                    self.log_message("混合组已暂停，按 Ctrl+Alt+F11 继续执行下一步")
                    self.queue_paused = True
                    return
            
            # 所有步骤完成
            self.log_message(f"✅ 混合组执行完成：{group_name}")
            self._mixed_group_session = None
            self.current_script_index += 1
            self.continue_or_finish()
        
        except Exception as e:
            self.log_message(f"执行混合组失败：{group_name} - {str(e)}")
            self._mixed_group_session = None
            self.current_script_index += 1
            self.continue_or_finish()
    
    def _execute_mixed_step(self, step, group_name, step_num, total_steps):
        """执行单个步骤，返回 (是否成功, 是否自动继续)"""
        self._signal_task_activity()
        step_type = step.get("type")
        wait_seconds = step.get("wait_seconds", 0.0)
        auto_continue = step.get("auto_continue", True)
        self.log_message(
            f"混合组 [{group_name}] 执行步骤 {step_num}/{total_steps}：{step_type} - {step.get('name', '')}")
        
        success = False
        
        if step_type == "script":
            script_name = step.get("name")
            if not script_name:
                self.log_message("步骤缺少脚本名")
                return False, False
            events = self.script_manager.load_script(script_name)
            if not events:
                self.log_message(f"脚本不存在或为空：{script_name}")
                return False, False
            self.player.current_script = script_name
            self.player.play_events(
                events,
                speed=max(1, int(self.speed_var.get())),
                repeat=1,
                progress_callback=lambda inc: self.update_total_progress(inc)
            )
            self.log_message(f"脚本执行完成：{script_name}")
            success = True
        
        elif step_type == "script_group":
            sg_name = step.get("name")
            if not sg_name:
                self.log_message("步骤缺少脚本组名")
                return False, False
            self._execute_script_group_internal(sg_name)
            success = True
        
        elif step_type == "screenshot_group":
            sg_name = step.get("name")
            if not sg_name:
                self.log_message("步骤缺少截图组名")
                return False, False
            if not self.screenshot_engine.set_active_group(sg_name):
                self.log_message(f"切换截图组失败：{sg_name}")
                return False, False
            if not self.screenshot_engine.tasks:
                self.log_message(f"截图组为空：{sg_name}")
                return False, False
            self.screenshot_engine.start()
            while self.screenshot_engine.running:
                if self.player.should_stop:
                    self.screenshot_engine.stop(log=False)
                    return False, False
                time.sleep(0.1)
            self.log_message(f"截图组执行完成：{sg_name}")
            success = True
        
        elif step_type == "screenshot_task":
            g_name = step.get("group_name")
            task_idx = step.get("task_index")
            if g_name is None or task_idx is None:
                self.log_message("步骤缺少截图任务组名或索引")
                return False, False
            try:
                success_flag = self.screenshot_engine.run_single_task(g_name, task_idx)
                if success_flag:
                    self.log_message("截图任务执行完成")
                else:
                    self.log_message("截图任务执行失败（可能未找到匹配）")
                success = True  # 不管匹配与否，任务执行完毕
            except Exception as e:
                self.log_message(f"执行截图任务出错：{str(e)}")
                return False, False
        
        else:
            self.log_message(f"未知步骤类型：{step_type}")
            return False, False
        
        # 执行成功后等待指定时间
        if success and wait_seconds > 0:
            self.log_message(f"等待 {wait_seconds} 秒...")
            time.sleep(wait_seconds)
        
        return success, auto_continue
    
    def _execute_script_group_internal(self, group_name):
        """内部执行脚本组（不依赖队列索引），用于混合组内调用"""
        try:
            group = self.script_group_manager.load_group(group_name)
            scripts = group.get("scripts", [])
            if not scripts:
                self.log_message(f"脚本组为空：{group_name}")
                return
            # 执行每个脚本
            for idx, script_item in enumerate(scripts, 1):
                if self.player.should_stop:
                    break
                script_name = script_item.get("name") if isinstance(script_item, dict) else script_item
                events = self.script_manager.load_script(script_name)
                if not events:
                    self.log_message(f"脚本组内脚本不存在或为空：{script_name}")
                    continue
                self.player.current_script = script_name
                self.player.play_events(
                    events,
                    speed=max(1, int(self.speed_var.get())),
                    repeat=1,
                    progress_callback=lambda inc: self.update_total_progress(inc)
                )
                self.log_message(f"脚本组内脚本执行完成：{script_name}")
                # 如果未开启自动继续，在混合组内我们不暂停，因为混合组本身会控制暂停
        except Exception as e:
            self.log_message(f"执行脚本组 {group_name} 出错：{str(e)}")
    
    def safe_start_execution(self):
        self.after(0, self.start_execution_by_f11)
    
    def start_execution_by_f11(self):
        if self.player.is_playing:
            self.log_message("当前已有脚本正在执行，请等待完成")
            return
        self._signal_task_activity()

        threading.Thread(target=self.process_next_script, daemon=True).start()
    
    def safe_stop_execution(self):
        """线程安全的停止执行方法"""
        self.after(0, self.stop_execution)
    
    def safe_toggle_recording(self):
        self.after(0, self.toggle_recording)
    
    def safe_stop_recording(self):
        self.after(0, self.stop_recording)
    
    def toggle_recording(self):
        if not self.recorder.is_recording:
            self.log_message("开始录制脚本")  #
            self.recorder.start_recording()
            self.show_info("提示", "开始录制...")
        else:
            self.stop_recording()
    
    def stop_recording(self):
        events = self.recorder.stop_recording()
        if events:
            script_name = self.ask_string("输入", "请输入脚本名称：")
            if script_name and script_name.strip() != "":
                self.script_manager.save_script(script_name, events)
                self.refresh_script_list()
                self.log_message(f"成功保存脚本：{script_name}")  # 新增日志
                self.show_info("提示", "录制保存成功！")
            else:
                self.log_message("用户取消了脚本保存")
    
    def show_info(self, title, message):
        """显示自动关闭的提示窗口"""
        top = tk.Toplevel(self)
        self._set_window_icon(top)  # 设置图标
        top.title(title)
        # 居中窗口
        top.geometry("+%d+%d" % (self.winfo_x() + 300, self.winfo_y() + 200))
        label = tk.Label(top, text=message, padx=20, pady=10)
        label.pack()
        top.after(2000, top.destroy)
    
    def ask_string(self, title, prompt):
        return simpledialog.askstring(title, prompt)
    
    def set_script_image(self):
        """为脚本设置关联的图片"""
        selected = self.script_list.curselection()
        if not selected:
            messagebox.showinfo("提示", "请先选择一个脚本")
            return
        
        script_name = self.script_list.get(selected[0])
        file_path = filedialog.askopenfilename(
            title="选择参考图像",
            filetypes=[("Image files", "*.png;*.jpg;*.jpeg;*.bmp")]
        )
        
        if not file_path:
            return
        
        try:
            # 打开图片并保存
            img = Image.open(file_path)
            saved_path = self.script_manager.save_image(script_name, img)
            self.log_message(f"为脚本 '{script_name}' 设置图片: {saved_path}")
            messagebox.showinfo("成功", f"已为脚本 '{script_name}' 设置图片")
        except Exception as e:
            messagebox.showerror("错误", f"设置图片失败: {str(e)}")
    
    def add_to_queue(self):
        selected = self.script_list.curselection()
        if selected:
            script_name = self.script_list.get(selected[0])
            
            img_path = self.script_manager.get_image_path(script_name)
            if not img_path:
                img_path = "无图片"
            
            repeat = simpledialog.askinteger("重复次数", "请输入重复次数：", minvalue=1)
            if repeat:
                threshold = simpledialog.askfloat("匹配阈值", "请输入图像匹配阈值(0.1-0.9):",
                                                  minvalue=0.1, maxvalue=0.9, initialvalue=0.5)
                if threshold is None:
                    threshold = 0.5
                
                # ---------- 如果队列为空，重置会话 ----------
                if not self.current_queue:
                    self.active_group_session = None
                    self.current_script_index = 0
                # -----------------------------------------
                
                self.current_queue.append((script_name, repeat, img_path, threshold))
                self.queue_list.insert(tk.END, f"{script_name} (x{repeat})")
    
    def remove_from_queue(self):
        selected = self.queue_list.curselection()
        if selected:
            index = selected[0]  # 添加[0]
            self.queue_list.delete(index)
            del self.current_queue[index]
    
    def clear_queue(self):
        """清空队列前停止执行，并重置所有执行状态"""
        # 停止当前执行
        if self.player.is_playing or self.player.paused:
            self.stop_execution()
        
        # 清空队列数据
        self.queue_list.delete(0, tk.END)
        self.current_queue = []
        
        # 重置执行状态（关键）
        self.active_group_session = None
        self.current_script_index = 0
        self.processed_events = 0
        self.total_events = 0
        self.queue_paused = False
        self.completed = False
        self.player.should_stop = False
        self.player.paused = False
        
        self._mixed_group_session = None
        
        self.log_message("队列已清空，执行状态已重置")
    
    def move_queue_item(self, direction):
        selected = self.queue_list.curselection()
        if selected:
            index = selected
            if 0 <= index + direction < self.queue_list.size():
                item = self.queue_list.get(index)
                script_data = self.current_queue[index]
                
                self.queue_list.delete(index)
                del self.current_queue[index]
                
                new_index = index + direction
                self.queue_list.insert(new_index, item)
                self.current_queue.insert(new_index, script_data)
                self.queue_list.select_set(new_index)
    
    def rename_script(self):
        selected = self.script_list.curselection()
        if selected:
            old_name = self.script_list.get(selected)
            new_name = simpledialog.askstring("重命名", "请输入新名称：", initialvalue=old_name)
            if new_name and new_name != old_name:
                try:
                    # 重命名脚本文件
                    os.rename(
                        os.path.join(self.script_manager.save_dir, f"{old_name}.json"),
                        os.path.join(self.script_manager.save_dir, f"{new_name}.json")
                    )
                    
                    # 重命名图片文件
                    old_img = os.path.join(self.script_manager.img_dir, f"{old_name}.png")
                    new_img = os.path.join(self.script_manager.img_dir, f"{new_name}.png")
                    if os.path.exists(old_img):
                        os.rename(old_img, new_img)
                    
                    self.refresh_script_list()
                    self.log_message(f"原脚本名称‘{old_name}’""更改为→"f"‘{new_name}’")
                except Exception as e:
                    messagebox.showerror("错误", str(e))
    
    def delete_script(self):
        selected = self.script_list.curselection()
        if selected:
            script_name = self.script_list.get(selected)
            if messagebox.askyesno("确认", f"确定删除脚本 {script_name} 吗？"):
                self.script_manager.delete_script(script_name)
                self.refresh_script_list()
                self.log_message(f"删除脚本：{script_name}")
    
    def start_execution(self):
        self._signal_task_activity()
        self.log_message(f"启动执行引擎 | 队列长度：{len(self.current_queue)}")
        self.status_label.config(text="执行中...")
        self.total_events = self.calculate_total_events()
        self.processed_events = 0
        self.update_progress(0)
        
        # 精确计算总时间
        try:
            speed = self.speed_var.get()
            if speed < 1:
                speed = 1
            total_seconds = self.calculate_total_time(speed)
            formatted_time = self.format_duration(total_seconds)
        except Exception as e:
            self.log_message(f"时间计算失败: {str(e)}")
            formatted_time = "N/A"
        
        self.show_info("开始执行",
                       f"开始执行脚本: {len(self.current_queue)} 个\n"
                       f"速度: {speed} 倍速\n"
                       f"预计时间: {formatted_time}")
        
        if not self.player.is_playing and self.current_queue:
            # 重置执行状态
            self.current_script_index = 0
            self.queue_paused = False
            self.active_group_session = None
            self._mixed_group_session = None
            self.player.should_stop = False
            self.player.paused = False
            self.completed = False
            
            # 直接使用 process_next_script 处理队列（支持字典格式、脚本组、截图组、混合组）
            threading.Thread(target=self.process_next_script, daemon=True).start()
    
    def image_detection_loop(self):
        """图像检测循环"""
        # self.log_message("图像检测线程启动")
        last_detected = None
        
        while self.player.is_playing or not self.completed:
            try:
                # 获取当前队列项
                current_item = None
                if self.current_script_index < len(self.current_queue):
                    current_item = self.current_queue[self.current_script_index]
                
                # 检查是否有匹配
                if self.image_matcher.match_found.is_set():
                    self.image_matcher.match_found.clear()
                    
                    # 获取匹配目标
                    target = self.image_matcher.current_target
                    if not target:
                        continue
                    
                    # 查找匹配的脚本
                    matched_script = None
                    for script_name, repeat, img_path, threshold in self.current_queue:
                        if img_path == target['path']:
                            matched_script = (script_name, repeat, img_path, threshold)
                            break
                    
                    if matched_script:
                        # 检查是否是当前正在执行的脚本
                        if current_item and current_item[0] == matched_script[0]:
                            self.log_message(f"检测到当前脚本图像: {matched_script[0]}, 继续执行")
                            continue
                        
                        # 查找匹配脚本在队列中的位置
                        matched_index = None
                        for idx, item in enumerate(self.current_queue):
                            if item[0] == matched_script[0]:
                                matched_index = idx
                                break
                        
                        if matched_index is not None:
                            # 中断当前脚本
                            self.log_message(
                                f"检测到匹配图像，中断当前脚本执行: {current_item[0] if current_item else '无'}")
                            self.player.interrupt()
                            
                            # 等待当前脚本停止
                            while self.player.is_playing:
                                time.sleep(0.05)
                            
                            # 设置当前脚本索引
                            self.current_script_index = matched_index
                            
                            # 执行匹配的脚本
                            script_name, repeat, img_path, threshold = matched_script
                            self.log_message(f"开始执行匹配脚本: {script_name}")
                            
                            # 更新图像匹配目标
                            self.image_matcher.set_target(img_path, threshold)
                            
                            # 执行脚本
                            self.execute_single_script(script_name, 1, self.speed_var.get())
                            
                            # 更新索引
                            self.current_script_index += 1
                            
                            last_detected = time.time()
                
                time.sleep(0.1)  # 避免过高CPU占用
            except Exception as e:
                self.log_message(f"图像检测错误: {str(e)}")
                time.sleep(1)
        
        # self.log_message("图像检测线程停止")
    
    def process_queue(self, speed):
        """处理整个执行队列（增强版）"""
        # 确保之前的执行完全停止
        if self.player.is_playing or self.player.paused:
            self.stop_execution()
        
        # 检查队列是否为空
        if not self.current_queue:
            self.log_message("错误：队列为空，无法执行")
            return
        
        self.completed = False
        self.processed_events = 0
        self.total_events = self.calculate_total_events()
        self.update_progress(0)
        
        # 重置当前脚本索引
        self.current_script_index = 0
        
        # 开始处理队列
        while self.current_script_index < len(self.current_queue) and not self.player.should_stop:
            script_name, repeat, img_path, threshold = self.current_queue[self.current_script_index]
            
            # 设置当前匹配目标
            # if img_path and os.path.exists(img_path):
            #     self.image_matcher.set_target(img_path, threshold)
            #     self.log_message(f"设置匹配目标: {script_name}, 阈值: {threshold}")
            # else:
            #     self.log_message(f"警告: 脚本 '{script_name}' 没有关联的图像，跳过图像检测")
            
            try:
                events = self.script_manager.load_script(script_name)
                self.log_message(f"执行脚本: {script_name} (×{repeat})")
                
                # 设置当前脚本名称
                self.player.current_script = script_name
                
                # 执行单个脚本
                self.player.play_events(
                    events,
                    speed,
                    repeat,
                    lambda inc: self.update_total_progress(inc)
                )
                
                # 自动继续逻辑
                if self.auto_continue_var.get() or self.current_script_index < len(self.current_queue) - 1:
                    self.current_script_index += 1
                else:
                    self.ask_continue()
                    while self.queue_paused and not self.player.should_stop:
                        time.sleep(0.1)
            
            except Exception as e:
                self.log_message(f"执行失败: {str(e)}")
                self.stop_execution()
                return
        
        if not self.player.should_stop:
            self.log_message("✅ 所有脚本执行完毕")
            self.update_progress(100, f"({self.total_events}/{self.total_events})")
            self.completed = True
            self.show_completion_dialog()
            self.image_matcher.stop()
    
    def show_completion_dialog(self):
        """显示完成提示"""
        self.status_label.config(text="执行完成")  # 新增状态更新
        if hasattr(self, 'completion_dialog') and self.completion_dialog.winfo_exists():
            self.completion_dialog.destroy()
        
        self.completion_dialog = tk.Toplevel(self)
        self._set_window_icon(self.completion_dialog)  # 设置图标
        self.completion_dialog.title("执行完成")
        self.completion_dialog.geometry(f"+{self.winfo_x() + 300}+{self.winfo_y() + 200}")
        label = tk.Label(self.completion_dialog, text="所有脚本已执行完毕！", padx=20, pady=10)
        label.pack()
        self.completion_dialog.after(3000, self.completion_dialog.destroy)
    
    def execute_single_script(self, script_name, repeat, speed):
        try:
            events = self.script_manager.load_script(script_name)
            if not events:
                self.log_message(f"脚本为空：{script_name}")
                return
            
            repeat = max(1, int(repeat))
            # 进度基准只统计本脚本自身的事件数（避免进度条瞬间冲到 100%）
            self.total_events = len(events) * repeat
            self.processed_events = 0
            self.update_progress(0, f"(0/{self.total_events})")
            
            # 设置当前脚本名称
            self.player.current_script = script_name
            
            # 执行脚本：每个事件回调 1，与 total_events 口径一致
            self.player.play_events(events, speed, repeat,
                                    lambda increment: self.update_total_progress(increment))
            
            if not self.player.should_stop:
                self.update_progress(100, f"({self.total_events}/{self.total_events})")
        
        except Exception as e:
            self.log_message(f"执行失败: {str(e)}")
            self.stop_execution()
    
    def auto_continue_next(self):
        """自动继续执行下一个脚本"""
        self.current_script_index += 1
        if self.current_script_index < len(self.current_queue):
            self.process_next_script()
        else:
            self.show_completion_dialog()
    
    def ask_continue(self):
        """询问是否继续执行"""
        dialog = tk.Toplevel(self)
        self._set_window_icon(dialog)  # 设置图标
        dialog.title("继续执行")
        dialog.geometry(f"+{self.winfo_x() + 200}+{self.winfo_y() + 200}")
        
        # 对话框内容
        label = tk.Label(dialog, text="是否继续执行下一个脚本？", padx=20, pady=10)
        label.pack(pady=10)
        
        button_frame = tk.Frame(dialog)
        button_frame.pack(pady=10)
        
        tk.Button(button_frame, text="是", command=lambda: self._continue_execution(dialog)).pack(side=tk.LEFT, padx=10)
        tk.Button(button_frame, text="否", command=dialog.destroy).pack(side=tk.LEFT, padx=10)
        
        dialog.transient(self)
        dialog.grab_set()
        self.wait_window(dialog)
    
    def _continue_execution(self, dialog):
        dialog.destroy()
        self.queue_paused = False
        self.process_next_script()
    
    def stop_execution(self):
        """完全停止执行并重置所有状态（同时停止截图流程）"""
        # 停止截图引擎（如果正在运行）
        if self.screenshot_engine.running:
            self.screenshot_engine.stop(log=False)
            self.log_message("已停止截图流程")
        
        self.player.should_stop = True
        self.player.paused = False
        self.player.interrupt_flag = True
        self._mixed_group_session = None  # 重置混合组会话
        self.queue_paused = False
        self.current_script_index = 0
        self.processed_events = 0
        self.total_events = 0
        self.image_matcher.stop()
        
        self.update_progress(0)
        self.log_message("执行已完全停止")
        self.status_label.config(text="已停止")
        try:
            self.after(0, lambda: self.progress_label.config(text="已停止"))
        except Exception:
            pass
        
        # 强制终止可能卡住的线程
        if hasattr(self.player, '_thread') and self.player._thread.is_alive():
            try:
                # 先尝试正常停止
                if hasattr(self.player, 'pause_condition'):
                    with self.player.pause_condition:
                        self.player.pause_condition.notify_all()
                self.player._thread.join(timeout=0.5)
            except RuntimeError:
                pass
        
        # 确保播放器状态重置
        self.player.is_playing = False
        self.player.paused = False
        self.player.should_stop = False
        
        # 更新UI
        self.after(0, self.progress.update)
    
    def open_task_manager(self):
        """打开定时任务管理窗口（只允许同时存在一个）"""
        win = getattr(self, "task_manager_dialog", None)
        try:
            if win is not None and win.winfo_exists():
                win.deiconify()
                win.lift()
                win.focus_set()
                return
        except Exception:
            pass
        self.task_manager_dialog = TaskManagementDialog(self, self.scheduler)
    
    # ---------- 按键触发（截图顺序识别点击） ----------
    def set_synthetic_input(self, active):
        """标记/取消标记“软件自己发出的按键”，用于过滤按键触发监听。"""
        if active:
            self.synthetic_input_depth = getattr(self, "synthetic_input_depth", 0) + 1
        else:
            self.synthetic_input_depth = max(0, getattr(self, "synthetic_input_depth", 0) - 1)
        # 钩子回调可能稍有延迟，留一点静默时间，避免自己发出的按键误触发
        self.synthetic_input_until = time.time() + 0.3
    
    def _trigger_key_token(self, key):
        """把 pynput 按键转成统一的比较用名称（左右修饰键合并）。"""
        try:
            ch = key.char
            if ch:
                return ch.lower()
        except Exception:
            pass
        name = str(key)
        if name.startswith("Key."):
            name = name[4:]
        mapping = {
            "ctrl_l": "ctrl", "ctrl_r": "ctrl",
            "shift_l": "shift", "shift_r": "shift",
            "alt_l": "alt", "alt_r": "alt", "alt_gr": "alt",
            "cmd_l": "cmd", "cmd_r": "cmd",
        }
        return mapping.get(name, name.lower())
    
    def _trigger_key_listener(self):
        from pynput import keyboard as kb
        
        def on_press(key):
            if not self.trigger_enabled:
                return
            # 软件自身模拟的按键不算
            if getattr(self, "synthetic_input_depth", 0) > 0:
                return
            if time.time() < getattr(self, "synthetic_input_until", 0):
                return
            token = self._trigger_key_token(key)
            self.trigger_pressed.add(token)
            if self.trigger_fired:
                return
            for step in self.trigger_steps:
                if set(step).issubset(self.trigger_pressed):
                    self.trigger_fired = True
                    self.after(0, self._on_trigger_key_fired)
                    break
        
        def on_release(key):
            token = self._trigger_key_token(key)
            self.trigger_pressed.discard(token)
            if not any(set(step).issubset(self.trigger_pressed) for step in self.trigger_steps):
                self.trigger_fired = False
        
        return kb.Listener(on_press=on_press, on_release=on_release)
    
    def enable_trigger_key(self):
        if not hasattr(self, "trigger_key_var"):
            return
        combo = self.trigger_key_var.get().strip()
        if not combo:
            messagebox.showerror("按键触发", "请先填写触发按键，例如 ctrl+alt+1 或 f8", parent=self)
            return
        steps = parse_key_sequence(combo)
        if not steps:
            messagebox.showerror(
                "按键触发",
                f"无法识别按键「{combo}」。\n可用写法：enter、f8、ctrl+alt+1、ctrl+shift+s",
                parent=self)
            return
        # 只支持“同时按下”的组合，取第一步
        tokens = []
        for key in steps[0]:
            tokens.append(self._trigger_key_token(key))
        if not tokens:
            messagebox.showerror("按键触发", "请填写有效的触发按键", parent=self)
            return
        self.trigger_steps = [tokens]
        self.trigger_pressed = set()
        self.trigger_fired = False
        self.trigger_enabled = True
        try:
            if self.trigger_listener is not None:
                self.trigger_listener.stop()
        except Exception:
            pass
        self.trigger_listener = self._trigger_key_listener()
        self.trigger_listener.start()
        if len(tokens) == 1:
            self.log_message(
                f"按键触发已启用：{combo}（单个按键在任何地方按下都会触发，建议用组合键）")
        else:
            self.log_message(f"按键触发已启用：{combo}")
        if hasattr(self, "trigger_toggle_btn"):
            self.trigger_toggle_btn.config(text="停用按键触发")
        if hasattr(self, "trigger_status_var"):
            self.trigger_status_var.set(f"已启用：{combo}（按一次即从头执行）")
        self.app_settings["screenshot_trigger_key"] = combo
        self.app_settings["screenshot_trigger_enabled"] = True
        save_app_settings(self.app_settings)
    
    def disable_trigger_key(self):
        self.trigger_enabled = False
        try:
            if self.trigger_listener is not None:
                self.trigger_listener.stop()
        except Exception:
            pass
        self.trigger_listener = None
        if hasattr(self, "trigger_toggle_btn"):
            self.trigger_toggle_btn.config(text="启用按键触发")
        if hasattr(self, "trigger_status_var"):
            self.trigger_status_var.set("未启用")
        self.log_message("按键触发已停用")
        self.app_settings["screenshot_trigger_enabled"] = False
        save_app_settings(self.app_settings)
    
    def toggle_trigger_key(self):
        if getattr(self, "trigger_enabled", False):
            self.disable_trigger_key()
        else:
            self.enable_trigger_key()
    
    def _on_trigger_key_fired(self):
        combo = self.trigger_key_var.get().strip() if hasattr(self, "trigger_key_var") else ""
        engine = self.screenshot_engine
        group_name = engine.active_group_name
        self.log_message(f"检测到按键 [{combo}]：截图组 [{group_name}] 从头开始执行")
        self.update_screenshot_mode_status(f"按键触发：从头执行 [{group_name}]")
        engine.trigger_restart()
    
    def set_screenshot_step_timeout(self, minutes):
        """设置单步防死机超时（分钟，0 = 关闭业务超时，仍有 10 分钟绝对兜底）。"""
        try:
            minutes = float(minutes)
        except Exception:
            minutes = 3.0
        minutes = max(0.0, min(120.0, minutes))
        self.screenshot_step_timeout_minutes = minutes
        self.screenshot_engine.step_timeout_seconds = minutes * 60
        self.app_settings["screenshot_step_timeout_minutes"] = minutes
        save_app_settings(self.app_settings)
        if minutes <= 0:
            self.log_message("已关闭单步超时保护")
        else:
            self.log_message(f"单步超时保护：{minutes:g} 分钟未成功则自动停止当前任务")
    
    def _apply_screenshot_timeout_from_ui(self):
        try:
            minutes = int(self.screenshot_timeout_var.get())
        except Exception:
            minutes = 3
        minutes = max(0, min(120, minutes))
        self.screenshot_timeout_var.set(minutes)
        self.set_screenshot_step_timeout(minutes)

    def _apply_skip_streak_from_ui(self):
        """保存“连续 N 个分支节点超时未命中自动停止”设置（0 = 关闭）。"""
        try:
            value = int(self.screenshot_skip_streak_var.get())
        except Exception:
            value = 10
        value = max(0, min(999, value))
        self.screenshot_skip_streak_var.set(value)
        self.screenshot_engine.max_skip_streak = value
        self.app_settings["screenshot_max_skip_streak"] = value
        save_app_settings(self.app_settings)
        if value <= 0:
            self.log_message("已关闭“连续未命中自动停止”")
        else:
            self.log_message(f"连续 {value} 个分支节点超时未命中将自动停止")

    def _apply_jitter_to_engine(self):
        """把持久化的抖动设置写入截图引擎（启动时调用）。"""
        try:
            eng = self.screenshot_engine
            eng.jitter_enabled = bool(self.app_settings.get("jitter_enabled", False))
            eng.jitter_px = max(0, min(20, int(self.app_settings.get("jitter_px", 2) or 0)))
            eng.jitter_delay_ms = max(0, min(3000, int(self.app_settings.get("jitter_delay_ms", 300) or 0)))
            eng.jitter_press_ms = max(0, min(500, int(self.app_settings.get("jitter_press_ms", 30) or 0)))
            eng.jitter_move_steps = max(0, min(12, int(self.app_settings.get("jitter_move_steps", 0) or 0)))
        except Exception:
            pass

    def _apply_jitter_from_ui(self):
        """保存高级设置里的拟人化输入参数。"""
        try:
            enabled = bool(self.jitter_enabled_var.get())
            px = max(0, min(20, int(self.jitter_px_var.get())))
            delay = max(0, min(3000, int(self.jitter_delay_var.get())))
            press = max(0, min(500, int(self.jitter_press_var.get())))
            steps = max(0, min(12, int(self.jitter_move_var.get())))
        except Exception:
            self.log_message("拟人化输入参数无效，已忽略")
            return
        self.app_settings["jitter_enabled"] = enabled
        self.app_settings["jitter_px"] = px
        self.app_settings["jitter_delay_ms"] = delay
        self.app_settings["jitter_press_ms"] = press
        self.app_settings["jitter_move_steps"] = steps
        save_app_settings(self.app_settings)
        self._apply_jitter_to_engine()
        if enabled:
            self.log_message(
                f"拟人化输入已启用：位置±{px}px、等待±{delay}ms、按压基准{press}ms、鼠标分段{steps}步")
        else:
            self.log_message("拟人化输入已关闭（输入恢复为精确、固定节奏）")

    def set_scheduler_countdown(self, value):
        """设置定时任务触发前的默认倒计时秒数（0 = 不提示）。"""
        try:
            value = int(float(value))
        except Exception:
            value = DEFAULT_SCHEDULER_COUNTDOWN
        self.scheduler_countdown = max(0, min(60, value))
        self.app_settings["scheduler_countdown"] = self.scheduler_countdown
        if save_app_settings(self.app_settings):
            self.log_message(f"定时任务启动倒计时默认值已设为 {self.scheduler_countdown} 秒")
        else:
            self.log_message("保存倒计时设置失败（不影响本次使用）")
    
    def on_close(self):
        """确保程序完全退出"""
        # 停止按键触发监听
        try:
            if getattr(self, "trigger_listener", None) is not None:
                self.trigger_listener.stop()
        except Exception:
            pass
        # 停止定时调度器
        self.scheduler.stop()
        # 同步保存定时任务
        self.scheduler.save_tasks_sync()

        # 停止手机联动轮询线程
        try:
            if self.phone_link is not None:
                self.phone_link.stop()
        except Exception:
            pass
        
        self.screenshot_engine.stop(log=False)
        
        # 停止所有正在运行的操作
        self.player.should_stop = True
        if self.recorder.is_recording:
            self.recorder.stop_recording()
        
        # 停止图像匹配
        self.image_matcher.stop()
        
        # 停止热键监听器
        if self.hotkey_listener:
            self.hotkey_listener.stop()
        
        # 关闭所有线程
        if hasattr(self.player, '_thread') and self.player._thread.is_alive():
            self.player._thread.join(timeout=0.5)

        # 释放保持唤醒，恢复系统空闲设置
        try:
            self._apply_keep_awake(False)
        except Exception:
            pass

        # 销毁窗口
        self.destroy()
        
        # 强制退出程序
        sys.exit(0)


if __name__ == "__main__":
    # ---------- 单实例保护（v1.10.1） ----------
    # 用 Windows 命名互斥体防止多开：重复启动时弹原生提示并退出。
    # 互斥体随进程退出自动释放，进程被杀也不会残留，不会出现"误判已在运行"。
    try:
        _k32 = ctypes.WinDLL("kernel32", use_last_error=True)
        _mutex_h = _k32.CreateMutexW(None, False, "MiaoXiangQiji_Home_SingleInstance_Mutex")
        if ctypes.get_last_error() == 183:  # ERROR_ALREADY_EXISTS：已有实例在运行
            ctypes.windll.user32.MessageBoxW(
                None,
                "喵想奇记已经在运行了！\n\n"
                "请查看任务栏，不要重复打开。\n"
                "如果任务栏找不到窗口，可在任务管理器里结束旧的「喵想奇记.exe」进程后再试。",
                "喵想奇记",
                0x40)  # MB_ICONINFORMATION
            sys.exit(0)
    except Exception:
        pass  # 检测异常时放行，不影响正常启动

    app = AutomationApp()
    app.mainloop()