"""행정재판 자동화 마스터 v13.3 (수동 이름 매핑 영구 저장 버전)

v13.3 변경 (2026. 11.)
 - .md 파일도 hwp·pdf와 똑같이 처리합니다. (사건번호 폴더 분류 → 가명화 → 옵시디언 _처리예정 전송)
   .md는 Kordoc을 거치지 않고 내용을 그대로 읽어 '{이름}_md.raw.md'로 저장한 뒤 같은 가명화를 적용합니다.
 - 프로그램이 만든 '.raw.md', '_masked.md' 파일은 원본으로 보지 않으므로 다시 처리되지 않습니다.

v12 대비 변경 (2026. 10.) 
 - Kordoc의 텍스트 섞임 현상을 우회하기 위해, 서두 자동 인식 대신 사용자 직접 입력 방식을 채택했습니다.
 - 새 사건일 경우 7칸의 '실명-가명' 입력 팝업창을 띄워 정확한 치환 규칙을 수집합니다.
 - 입력된 규칙은 해당 사건 폴더의 masking.json에 '_당사자확인' 키와 함께 영구 저장되어, 
   추후 같은 사건의 다른 서면이 들어와도 팝업 없이 자동으로 규칙이 적용됩니다.

v13.1 변경 (2026. 10.)
 - 한 번 옵시디언으로 보낸 파일은, 규칙 변경 등으로 다시 가명화되더라도 재전송하지 않습니다.
   (팝업 등록 후 기존 서면이 '(1)' 이름으로 중복 생성되던 문제 해결)
 - 예전 서면을 새 규칙으로 다시 받고 싶으면 _sent.json에서 해당 파일 항목만 지우고 실행하세요.

v13.2 변경 (2026. 10.)
 - 주소 행 삭제 정규식을 좁혔습니다. '지역명 + (시·군·구) + 도로명/지번 + 번호' 형태의 행만 지우고,
   '…다.'로 끝나는 문장 행은 지우지 않습니다. ("경기 침체로 …", "서울특별시장이 …" 같은 본문 보호)
 - 대법원 판결 파일명에 실제 상고심 번호를 쓰지 않고, 다른 서면처럼 가짜 사건번호 폴더명을 씁니다.
 - 대법원 판결 서두의 '사건 2025두12345'를 찾아 이 사건의 상고심 번호를 masking.json에 자동 등록합니다.
   (예: "2025두12345": "3025듀123450") → 본문과 이후 들어오는 서면에서도 가려집니다.
   인용된 다른 대법원 판례 번호는 그대로 둡니다.
"""
import os
import re
import json
import glob
import time
import shutil
import queue
import tempfile
import threading
import subprocess
import tkinter as tk
from tkinter import messagebox, scrolledtext

# ==========================================
# 1. 환경 설정 및 상수
# ==========================================
INBOX_DIR = r"C:\Users\Administrator\Desktop\Downloads"
CASES_DIR = r"C:\Users\Administrator\Desktop\CaseFiles_All"
# 원래 사용하시던 옵시디언 처리예정 폴더로 복구했습니다.
OBSIDIAN_DIR = r"C:\Users\Administrator\Desktop\Obsidian\_처리예정"
SENT_LOG = os.path.join(CASES_DIR, "_sent.json")   
KORDOC_DIR = r"C:\Kordoc_Offline"

CONVERT_TIMEOUT = 300
MIN_TEXT_LEN = 50
SKIP_EXT = {".crdownload", ".part", ".tmp", ".download"}
RAW_EXTS = (".hwp", ".hwpx", ".pdf", ".md")
GENERATED_SUFFIXES = (".raw.md", "_masked.md")   # 프로그램이 만든 파일(원본 아님)

def is_raw_source(path):
    """사건 폴더 안의 원본 서면인지 판단합니다. 프로그램이 만든 md는 제외합니다."""
    low = path.lower()
    return low.endswith(RAW_EXTS) and not low.endswith(GENERATED_SUFFIXES)

def read_text_file(path):
    """md 원본을 읽습니다. UTF-8이 아니면 한글 윈도우 인코딩(cp949)으로 다시 시도합니다."""
    for enc in ("utf-8-sig", "cp949"):
        try:
            with open(path, "r", encoding=enc) as f:
                return f.read()
        except UnicodeDecodeError:
            continue
    with open(path, "r", encoding="utf-8", errors="replace") as f:
        return f.read()

# 가명화 대상 사건부호
SIGN_MAP = {
    "재구합": "재규합", "재누": "재뉴",
    "구합": "규합", "구단": "규단", "구확": "규확", "구": "규",
    "누": "뉴", "아": "야", "루": "류",
}
_types = "|".join(sorted(SIGN_MAP, key=len, reverse=True))
_SEP = r"(?:\s?\|)?\s?"
CASE_PATTERN = re.compile(rf"(?<!\d)((?:19|20)\d{{2}})({_SEP})({_types})({_SEP})(\d{{1,7}})(?!\d)")

# 고유식별정보 정규식
RRN_PATTERN = re.compile(
    r"(?<!\d)\d{2}(?:0[1-9]|1[0-2])(?:0[1-9]|[12]\d|3[01])\s?[-‐‑–−]\s?[1-8]\d{6}(?!\d)"
)

# 판결문 서두 당사자 주소 행 삭제용 정규식
REGION_PREFIX = (
    r"(?:서울(?:특별시)?|부산(?:광역시)?|대구(?:광역시)?|인천(?:광역시)?|광주(?:광역시)?|"
    r"대전(?:광역시)?|울산(?:광역시)?|세종(?:특별자치시)?|경기(?:도)?|강원(?:특별자치도|도)?|"
    r"충(?:청)?북도|충북|충(?:청)?남도|충남|전(?:라)?북(?:특별자치)?도|전북|전(?:라)?남도|전남|"
    r"경(?:상)?북도|경북|경(?:상)?남도|경남|제주(?:특별자치도)?)"
)

ADDR_LABEL_PATTERN = re.compile(
    r"^[ \t]*(?:주\s*소|소\s*재\s*지|송\s*달\s*장\s*소|등\s*록\s*기\s*준\s*지)[:\s].*$\r?\n?",
    re.MULTILINE
)

# 주소 행: 지역명 + (시·군·구 0개 이상) + 도로명(…로/길 + 번호) 또는 지번(…동/리/가 + 번호)
# '…다.'로 끝나는 행(본문 문장)은 주소로 보지 않습니다.
ADDR_LINE_PATTERN = re.compile(
    rf"^[ \t]*(?![^\n]*다\.?[ \t\r]*$)"
    rf"{REGION_PREFIX}\s+"
    rf"(?:[가-힣]+(?:시|군|구)\s+)*"
    rf"(?:[가-힣0-9]+(?:로|길)\s*\d|[가-힣0-9]+(?:동|리|가)\s*\d+(?:-\d+)?(?=\s|,|번지|$))"
    rf"[^\n]*\r?\n?",
    re.MULTILINE
)

DEFAULT_MASKING_TEMPLATE = {
    "_가이드": (
        "치환은 '찾을문자': '바꿀문자', "
        "포함 행 삭제는 '찾을문자': '__DELETE_LINE__', "
        "시작 행 삭제는 '찾을문자': '__DELETE_LINE_START__' 형식으로 지정하세요."
    ),
    "서울행정법원": "SAC",
    "서울고등법원": "SHC",
    "서  울  고  등  법  원": "SHC",
    "제 8 -": "",
    "의견서": "J00",
    "출력자:": "__DELETE_LINE_START__",
    "법원명:": "__DELETE_LINE_START__",
    " 판사 ": "__DELETE_LINE__",
}

# ==========================================
# 2. 로깅 및 GUI 큐
# ==========================================
log_queue = queue.Queue()

def log_msg(msg):
    log_queue.put(msg)

def poll_log():
    try:
        while True:
            text_log.insert(tk.END, log_queue.get_nowait() + "\n")
            text_log.see(tk.END)
    except queue.Empty:
        pass
    root.after(100, poll_log)

# ==========================================
# 3. 유틸리티 및 가명화 변환 함수
# ==========================================
def safe_filename(name):
    return re.sub(r'[\\/:*?"<>|\[\]#^]', "_", name).strip()

def unique_path(path):
    if not os.path.exists(path):
        return path
    base, ext = os.path.splitext(path)
    i = 1
    while os.path.exists(f"{base} ({i}){ext}"):
        i += 1
    return f"{base} ({i}){ext}"

def is_file_ready(filepath, retries=3, delay=0.5):
    for _ in range(retries):
        try:
            with open(filepath, "a+b"):
                return True
        except (PermissionError, IOError):
            time.sleep(delay)
    return False

def _fake(m, keep_sep=True):
    year, sep1, sign, sep2, num = m.groups()
    if not keep_sep:
        sep1 = sep2 = ""
    return f"{int(year) + 1000}{sep1}{SIGN_MAP[sign]}{sep2}{num}0"

def transform_case_number(m):
    return _fake(m, keep_sep=False)

def mask_case_numbers(text):
    return CASE_PATTERN.sub(_fake, text)

DOC_KINDS = [
    ("항소이유", "항소이유서"),
    ("준비서면", "준비서면"),
    ("참고서면", "참고서면"),
    ("답변서", "답변서"),
    ("사실조회", "사실조회서"),
    ("항소장", "항소장"),
    ("소장", "소장"),
    ("대법", "대법원 판결"),
    ("2심", "환송 전 항소심 판결문"),
    ("항소심", "환송 전 항소심 판결문"),
    ("1심", "1심 판결문"),
    ("판결", "1심 판결문"),
]
# 대법원 판결 서두의 '사 건  2025두12345'에서 이 사건 자신의 상고심 번호를 찾습니다.
SC_OWN_PATTERN = re.compile(r"사\s*건[\s|:]{0,10}((?:19|20)\d{2})\s?(재두|두)\s?(\d{1,7})(?!\d)")
SC_SIGN_MAP = {"두": "듀", "재두": "재듀"}
COURT_WORDS = ["서울고등법원", "서울행정법원", "SHC", "SAC"]

def output_name(case_no, stem, content, rules):
    # 대법원 판결도 실제 상고심 번호 대신 가짜 사건번호(폴더명)로 이름을 붙입니다.
    kind = next((k for key, k in DOC_KINDS if key in stem), None)
    if kind is None:
        rest = mask_filename(stem, rules).replace(case_no, "")
        for w in COURT_WORDS:
            rest = rest.replace(w, "")
        kind = re.sub(r"[\s_\-]+", " ", rest).strip() or "문서"
    return safe_filename(f"서울고등법원 {case_no} {kind}.md")

def mask_filename(name, rules):
    name = mask_case_numbers(name)
    special_commands = {"__DELETE_LINE__", "__DELETE_LINE_START__"}
    normal_rules = {k: v for k, v in rules.items() if v not in special_commands}
    for key in sorted(normal_rules, key=len, reverse=True):
        name = name.replace(key, normal_rules[key])
    return safe_filename(name)

def remove_addresses(text):
    text = ADDR_LABEL_PATTERN.sub("", text)
    text = ADDR_LINE_PATTERN.sub("", text)
    return text

def ensure_masking_template(folder_path):
    json_path = os.path.join(folder_path, "masking.json")
    if not os.path.exists(json_path):
        try:
            with open(json_path, "w", encoding="utf-8-sig") as f:
                json.dump(DEFAULT_MASKING_TEMPLATE, f, ensure_ascii=False, indent=2)
            log_msg(f" ℹ 기본 masking.json 생성 완료: {os.path.basename(folder_path)}")
        except Exception as e:
            log_msg(f" ⚠ masking.json 생성 실패 ({folder_path}): {e}")

def load_masking_rules(folder_path):
    json_path = os.path.join(folder_path, "masking.json")
    if not os.path.exists(json_path):
        ensure_masking_template(folder_path)
        return {}, 0
    try:
        with open(json_path, "r", encoding="utf-8-sig") as f:
            rules = json.load(f)
        if not isinstance(rules, dict):
            raise ValueError("최상위가 { } 형태의 JSON 객체여야 합니다.")
    except Exception as e:
        raise RuntimeError(f"masking.json 오류 ({folder_path}): {e}")

    valid_rules = {
        k: str(v)
        for k, v in rules.items()
        if isinstance(k, str) and k.strip() and not k.strip().startswith("_")
    }
    return valid_rules, os.path.getmtime(json_path)

def apply_masking(text, rules):
    text = RRN_PATTERN.sub("[고유식별정보 Omitted]", text)
    text = mask_case_numbers(text)
    text = remove_addresses(text)

    start_del_keys = [k for k, v in rules.items() if v == "__DELETE_LINE_START__"]
    for key in start_del_keys:
        escaped_key = re.escape(key.strip())
        pattern = re.compile(rf"^[ \t]*{escaped_key}.*$\r?\n?", re.MULTILINE)
        text = pattern.sub("", text)

    delete_line_keys = [k for k, v in rules.items() if v == "__DELETE_LINE__"]
    for key in delete_line_keys:
        escaped_key = re.escape(key)
        pattern = re.compile(rf"^.*{escaped_key}.*$\r?\n?", re.MULTILINE)
        text = pattern.sub("", text)

    special_commands = {"__DELETE_LINE__", "__DELETE_LINE_START__"}
    normal_rules = {k: v for k, v in rules.items() if v not in special_commands}
    for key in sorted(normal_rules, key=len, reverse=True):
        text = text.replace(key, normal_rules[key])

    return text

# ==========================================
# 3-1. 당사자 수동 매핑 및 masking.json 등록
# ==========================================
CONFIRM_KEY = "_당사자확인"

def read_masking_json(folder_path):
    with open(os.path.join(folder_path, "masking.json"), "r", encoding="utf-8-sig") as f:
        return json.load(f)

def party_confirmed(folder_path):
    """이 사건 폴더의 masking.json에 당사자 확인 내역이 있는지 체크"""
    try:
        return CONFIRM_KEY in read_masking_json(folder_path)
    except Exception:
        return False

def ask_manual_mapping(folder_name):
    """메인 화면에 7칸 확인 창을 띄우고 답을 기다립니다."""
    done = threading.Event()
    result = {"pairs": None}

    def build():
        win = tk.Toplevel(root)
        win.title(f"당사자 이름 수동 등록 - {folder_name}")
        win.geometry("450x380")
        win.transient(root)
        win.grab_set()

        f_ = ("Malgun Gothic", 9)
        tk.Label(
            win, 
            text=f"[{folder_name}]\n마스킹할 실명과 가명을 직접 입력하세요.\n(입력하지 않은 칸은 무시됩니다)", 
            font=("Malgun Gothic", 10, "bold"), 
            pady=10
        ).pack()

        table_frame = tk.Frame(win)
        table_frame.pack(pady=5)

        tk.Label(table_frame, text="원래 이름(실명)", font=("Malgun Gothic", 9, "bold")).grid(row=0, column=0, padx=10, pady=5)
        tk.Label(table_frame, text="변경할 이름(가명)", font=("Malgun Gothic", 9, "bold")).grid(row=0, column=1, padx=10, pady=5)

        entries = []
        for i in range(7):
            e_real = tk.Entry(table_frame, width=18, font=("Malgun Gothic", 10))
            e_fake = tk.Entry(table_frame, width=18, font=("Malgun Gothic", 10))
            e_real.grid(row=i+1, column=0, padx=5, pady=3)
            e_fake.grid(row=i+1, column=1, padx=5, pady=3)
            entries.append((e_real, e_fake))

        def finish(pairs):
            result["pairs"] = pairs
            win.grab_release()
            win.destroy()
            done.set()

        def on_ok():
            pairs = []
            for e_real, e_fake in entries:
                r = e_real.get().strip()
                f = e_fake.get().strip()
                if r and f:
                    pairs.append((r, f))
            finish(pairs)

        btns = tk.Frame(win)
        btns.pack(fill="x", padx=10, pady=15)
        
        # 버튼 구성
        tk.Button(btns, text="규칙 등록", width=12, bg="#0052cc", fg="white",
                  font=("Malgun Gothic", 10, "bold"), command=on_ok).pack(side="right")
        tk.Button(btns, text="이번엔 보류", font=f_,
                  command=lambda: finish(None)).pack(side="right", padx=6)
        tk.Button(btns, text="가릴 사람 없음", font=f_,
                  command=lambda: finish([])).pack(side="left", padx=6)

        win.protocol("WM_DELETE_WINDOW", lambda: finish(None))

    root.after(0, build)
    done.wait()
    return result["pairs"]

def check_manual_mapping(folder_path, folder_name):
    """당사자 확인이 안 된 새 사건이면 팝업을 띄우고 규칙을 저장합니다."""
    if party_confirmed(folder_path):
        return True
    
    pairs = ask_manual_mapping(folder_name)
    if pairs is None:
        log_msg(f" ⏸ 당사자 등록 보류: {folder_name} → 이 사건 파일은 옵시디언으로 보내지 않습니다.")
        return False
        
    # 확인된 치환 규칙을 masking.json에 영구 저장 (기존 규칙은 유지)
    data = read_masking_json(folder_path)
    for real, fake in pairs:
        data[real] = fake
        
    summary = ", ".join(f"{r} → {f}" for r, f in pairs) or "가릴 사람 없음"
    data[CONFIRM_KEY] = f"{summary} ({time.strftime('%Y-%m-%d')})"
    
    with open(os.path.join(folder_path, "masking.json"), "w", encoding="utf-8-sig") as f:
        json.dump(data, f, ensure_ascii=False, indent=2)
        
    log_msg(f" ✓ 당사자 등록 완료: {folder_name} ({summary})")
    return True

def register_own_sc_number(folder_path, folder_name, converted):
    """대법원 판결 서두에서 이 사건의 상고심 번호를 찾아 masking.json에 치환 규칙으로 등록합니다.
    새로 등록한 것이 있으면 True를 돌려줍니다."""
    found = {}
    for raw_file, raw_md_file, _ in converted:
        if "대법" not in os.path.basename(raw_file):
            continue
        try:
            with open(raw_md_file, "r", encoding="utf-8") as f:
                head = f.read(3000)
        except Exception:
            continue
        m = SC_OWN_PATTERN.search(head)
        if m:
            year, sign, num = m.groups()
            found[f"{year}{sign}{num}"] = f"{int(year) + 1000}{SC_SIGN_MAP[sign]}{num}0"
    if not found:
        return False

    try:
        data = read_masking_json(folder_path)
    except Exception as e:
        log_msg(f" ⚠ 상고심 번호 등록 실패 ({folder_name}): {e}")
        return False
    new = {real: fake for real, fake in found.items() if real not in data}
    if not new:
        return False
    data.update(new)
    with open(os.path.join(folder_path, "masking.json"), "w", encoding="utf-8-sig") as f:
        json.dump(data, f, ensure_ascii=False, indent=2)
    log_msg(f" ✓ 상고심 번호 자동 등록: {folder_name} ({', '.join(new.values())})")
    return True

# ==========================================
# 4. 파이프라인 단계
# ==========================================
def convert_with_kordoc(raw_file):
    env = os.environ.copy()
    env["KORDOC_OFFLINE"] = "1"
    stem = os.path.splitext(os.path.basename(raw_file))[0]

    creationflags = 0
    if os.name == "nt":
        creationflags = subprocess.CREATE_NO_WINDOW

    with tempfile.TemporaryDirectory() as tmp:
        cmd = ["npx.cmd", "kordoc", raw_file, "-d", tmp]
        result = subprocess.run(
            cmd, env=env, cwd=KORDOC_DIR,
            capture_output=True, text=True,
            encoding="utf-8", errors="replace",
            timeout=CONVERT_TIMEOUT,
            creationflags=creationflags
        )
        outputs = glob.glob(os.path.join(tmp, "**", "*.md"), recursive=True)
        if not outputs:
            err = (result.stderr or result.stdout or "").strip()[:300]
            raise RuntimeError(f"kordoc 변환 실패 (코드 {result.returncode}): {err}")
        if result.returncode != 0:
            log_msg(f" ⚠ kordoc 경고 (종료 코드 {result.returncode}), 결과 파일 생성됨")

        same = [p for p in outputs if os.path.basename(p).startswith(stem)]
        target = same[0] if same else outputs[0]
        with open(target, "r", encoding="utf-8-sig") as f:
            return f.read()

def step1_sort_inbox():
    log_msg("\n[1단계] 새 파일 가상 사건번호 폴더 분류 중...")
    moved = 0
    for name in os.listdir(INBOX_DIR):
        file_path = os.path.join(INBOX_DIR, name)
        if not os.path.isfile(file_path):
            continue
        if os.path.splitext(name)[1].lower() in SKIP_EXT:
            log_msg(f" ⚠ 다운로드 중인 파일 건너뜀: {name}")
            continue

        match = CASE_PATTERN.search(name)
        if not match:
            continue

        if not is_file_ready(file_path):
            log_msg(f" ⚠ 파일 쓰기 잠금 상태로 인해 보류: {name}")
            continue

        fake_case = transform_case_number(match)

        try:
            target_folder = os.path.join(CASES_DIR, fake_case)
            os.makedirs(target_folder, exist_ok=True)
            ensure_masking_template(target_folder)

            new_filename = mask_case_numbers(name)
            dest = unique_path(os.path.join(target_folder, new_filename))

            shutil.move(file_path, dest)
            moved += 1
            log_msg(f" ➔ 이동: {name} -> {fake_case}/{new_filename}")
        except Exception as e:
            log_msg(f" ✖ 이동 실패 ({name}): {e}")
    log_msg(f" (이동 완료: {moved}건)")

def step2_convert_and_mask():
    log_msg("\n[2~3단계] Kordoc 변환 및 가명화 처리 중...")
    done = []
    held = set()            # 팝업에서 보류를 선택한 사건(보내지 않음)
    sent = load_sent_log()
    for folder_name in sorted(os.listdir(CASES_DIR)):
        folder_path = os.path.join(CASES_DIR, folder_name)
        if not os.path.isdir(folder_path):
            continue

        try:
            rules, rules_mtime = load_masking_rules(folder_path)
        except RuntimeError as e:
            log_msg(f" ✖ {e}  → 사건 폴더 건너뜀")
            continue

        raw_files = [p for p in glob.glob(os.path.join(folder_path, "*"))
                     if os.path.isfile(p) and is_raw_source(p)]

        # [A] Kordoc 변환
        converted = []
        for raw_file in raw_files:
            stem, ext = os.path.splitext(os.path.basename(raw_file))
            raw_md_file = os.path.join(folder_path, f"{stem}_{ext[1:].lower()}.raw.md")
            masked_file = os.path.join(folder_path, f"{stem}_{ext[1:].lower()}_masked.md")
            raw_mtime = os.path.getmtime(raw_file)

            need_kordoc = not os.path.exists(raw_md_file) or (os.path.getmtime(raw_md_file) < raw_mtime)

            if need_kordoc:
                try:
                    if ext.lower() == ".md":
                        log_msg(f" ➔ md 원본 읽는 중: {os.path.basename(raw_file)}")
                        content = read_text_file(raw_file)
                    else:
                        log_msg(f" ➔ Kordoc 문서 변환 중: {os.path.basename(raw_file)}")
                        content = convert_with_kordoc(raw_file)
                    if len(content.strip()) < MIN_TEXT_LEN:
                        log_msg(f" ⚠ 텍스트 부족 (스캔본 의심): {os.path.basename(raw_file)} → 건너뜀")
                        continue
                    with open(raw_md_file, "w", encoding="utf-8") as f:
                        f.write(content)
                except subprocess.TimeoutExpired:
                    log_msg(f" ✖ 시간 초과: {os.path.basename(raw_file)}")
                    continue
                except Exception as e:
                    log_msg(f" ✖ 변환 실패 ({os.path.basename(raw_file)}): {e}")
                    continue
            converted.append((raw_file, raw_md_file, masked_file))

        if not converted:
            continue

        # [B] 새 파일이 있으면 수동 매핑 팝업 확인 (이미 확인된 사건은 패스됨)
        def _pending(raw_md_file, masked_file):
            if not os.path.exists(masked_file):
                return True
            m = os.path.getmtime(masked_file)
            return (m < os.path.getmtime(raw_md_file) or m < rules_mtime
                    or sent.get(masked_file, {}).get("mtime", 0) < m)

        if any(_pending(rm, mf) for _, rm, mf in converted):
            # 새로 가명화할 파일이 있는 경우에만 팝업 로직 진입
            if not check_manual_mapping(folder_path, folder_name):
                held.add(folder_name)               # 가명화는 하되 옵시디언 전송은 보류
            try:
                # 팝업에서 새로 등록된 규칙을 반영하기 위해 다시 로드
                rules, rules_mtime = load_masking_rules(folder_path)   
            except RuntimeError as e:
                log_msg(f" ✖ {e}  → 사건 폴더 건너뜀")
                continue

        # [B-2] 대법원 판결이 있으면 이 사건의 상고심 번호를 가명화 규칙으로 등록
        if register_own_sc_number(folder_path, folder_name, converted):
            try:
                rules, rules_mtime = load_masking_rules(folder_path)
            except RuntimeError as e:
                log_msg(f" ✖ {e}  → 사건 폴더 건너뜀")
                continue

        # [C] 마스킹 적용
        for raw_file, raw_md_file, masked_file in converted:
            need_masking = (
                not os.path.exists(masked_file) or
                (os.path.getmtime(masked_file) < os.path.getmtime(raw_md_file)) or
                (os.path.getmtime(masked_file) < rules_mtime)
            )

            if need_masking:
                try:
                    log_msg(f" ➔ 가명화 적용/갱신: {os.path.basename(masked_file)}")
                    with open(raw_md_file, "r", encoding="utf-8") as f:
                        content = f.read()
                    masked_content = apply_masking(content, rules)

                    with open(masked_file, "w", encoding="utf-8") as f:
                        f.write(masked_content)
                    done.append((masked_file, folder_name))
                    log_msg(f"    ✓ 완료: {os.path.basename(masked_file)}")
                except Exception as e:
                    log_msg(f" ✖ 가명화 실패 ({os.path.basename(raw_file)}): {e}")
            else:
                done.append((masked_file, folder_name))

    return done, held

def load_sent_log():
    if not os.path.exists(SENT_LOG):
        return {}
    try:
        with open(SENT_LOG, "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception as e:
        log_msg(f" ⚠ 보낸 기록(_sent.json)을 읽지 못해 새로 만듭니다: {e}")
        return {}

def step3_send_to_obsidian(items, held=frozenset()):
    log_msg("\n[4단계] 옵시디언 전송 (처음 들어온 파일만)...")
    sent = load_sent_log()
    n_sent = n_skip = n_held = 0
    for masked_file, folder_name in items:
        try:
            mtime = os.path.getmtime(masked_file)
            rec = sent.get(masked_file)
            if rec:                              # 한 번 보낸 파일은 다시 보내지 않음
                if rec.get("mtime", 0) < mtime:
                    rec["mtime"] = mtime         # 재가명화된 시각만 기록 갱신
                n_skip += 1
                continue
            if folder_name in held or not party_confirmed(os.path.dirname(masked_file)):
                n_held += 1
                continue

            rules, _ = load_masking_rules(os.path.dirname(masked_file))
            base = os.path.basename(masked_file)
            stem = re.sub(r"_(pdf|hwp|hwpx|md)_masked\.md$", "", base, flags=re.I)
            with open(masked_file, "r", encoding="utf-8") as f:
                content = f.read()

            dest = unique_path(os.path.join(OBSIDIAN_DIR, output_name(folder_name, stem, content, rules)))

            shutil.copy2(masked_file, dest)
            sent[masked_file] = {"mtime": mtime, "dest": os.path.basename(dest), "sent": time.strftime("%Y-%m-%d %H:%M")}
            n_sent += 1
            log_msg(f" ➔ 전송: {os.path.basename(dest)}")
        except Exception as e:
            log_msg(f" ✖ 전송 실패 ({masked_file}): {e}")
    try:
        with open(SENT_LOG, "w", encoding="utf-8") as f:
            json.dump(sent, f, ensure_ascii=False, indent=1)
    except Exception as e:
        log_msg(f" ⚠ 보낸 기록 저장 실패: {e}")
    log_msg(f" (전송 {n_sent}건, 이미 보내서 건너뜀 {n_skip}건, 등록 보류로 전송 안함 {n_held}건)")
    return n_sent

def seed_sent_log():
    if os.path.exists(SENT_LOG):
        log_msg(f" ℹ 보낸 기록이 이미 있어 아무것도 하지 않았습니다: {SENT_LOG}")
        return 0
    sent = {}
    for folder_name in sorted(os.listdir(CASES_DIR)):
        folder_path = os.path.join(CASES_DIR, folder_name)
        if not os.path.isdir(folder_path):
            continue
        for masked_file in glob.glob(os.path.join(folder_path, "*_masked.md")):
            sent[masked_file] = {"mtime": os.path.getmtime(masked_file), "dest": "",
                                 "sent": "첫 1회 기록"}
    with open(SENT_LOG, "w", encoding="utf-8") as f:
        json.dump(sent, f, ensure_ascii=False, indent=1)
    log_msg(f" ✓ 기존 파일 {len(sent)}개를 '보냄'으로 기록했습니다(복사 없음): {SENT_LOG}")
    return len(sent)

def seed_thread():
    try:
        n = seed_sent_log()
        root.after(0, lambda: messagebox.showinfo("첫 1회 기록", f"기존 파일 {n}개를 보낸 것으로 기록했습니다." if n else "기록할 것이 없거나 이미 기록되어 있습니다."))
    except Exception as e:
        log_msg(f" ✖ 첫 1회 기록 실패: {e}")
        root.after(0, lambda: messagebox.showerror("오류", str(e)))
    finally:
        root.after(0, lambda: (run_btn.config(state="normal"), seed_btn.config(state="normal")))

def run_seed():
    if os.path.exists(SENT_LOG):
        messagebox.showinfo("첫 1회 기록", "보낸 기록(_sent.json)이 이미 있습니다. 누를 필요가 없습니다.")
        return
    if not messagebox.askyesno("첫 1회 기록",
            "CaseFiles_All에 있는 기존 파일을 옵시디언으로 보내지 않고\n"
            "'이미 보낸 것'으로만 기록합니다.\n\n"
            "처음 쓸 때 한 번만 누르세요. 진행할까요?"):
        return
    run_btn.config(state="disabled"); seed_btn.config(state="disabled")
    threading.Thread(target=seed_thread, daemon=True).start()

def run_pipeline_thread():
    ok = 0
    try:
        log_msg("=== 통합 마스터 자동화 파이프라인 시작 ===")
        for d in (INBOX_DIR, CASES_DIR, OBSIDIAN_DIR):
            os.makedirs(d, exist_ok=True)

        step1_sort_inbox()
        items, held = step2_convert_and_mask()
        ok = step3_send_to_obsidian(items, held)
        
        log_msg("\n=== 모든 작업이 완료되었습니다 ===")
        msg = f"{ok}개 문서를 옵시디언으로 보냈습니다."
        if held:
            msg += f"\n\n당사자 등록을 보류한 사건 {len(held)}건은 보내지 않았습니다:\n" + "\n".join(sorted(held))
        root.after(0, lambda: messagebox.showinfo("완료", msg))
    except Exception as e:
        log_msg(f"\n✖ 치명적 오류 발생: {e}")
        root.after(0, lambda: messagebox.showerror("오류", str(e)))
    finally:
        root.after(0, lambda: (run_btn.config(state="normal"), seed_btn.config(state="normal")))

def run_master_pipeline():
    run_btn.config(state="disabled"); seed_btn.config(state="disabled")
    threading.Thread(target=run_pipeline_thread, daemon=True).start()

# ==========================================
# 5. Tkinter GUI 레이아웃
# ==========================================
def build_gui():
    global root, run_btn, seed_btn, text_log
    root = tk.Tk()
    root.title("행정재판 자동화 마스터 v13.3 (수동 팝업 매핑 영구저장판)")
    root.geometry("640x500")
    root.configure(padx=15, pady=15)

    tk.Label(
        root,
        text="재판 기록 원클릭 가명화 & 옵시디언 동기화기",
        font=("Malgun Gothic", 14, "bold")
    ).pack(pady=(0, 10))

    run_btn = tk.Button(
        root,
        text="🚀 통합 파이프라인 전체 실행",
        command=run_master_pipeline,
        bg="#0052cc",
        fg="white",
        font=("Malgun Gothic", 12, "bold"),
        height=2
    )
    run_btn.pack(fill="x", pady=5)

    seed_btn = tk.Button(
        root,
        text="🗂 기존 파일을 보낸 것으로 기록 (처음 1회만)",
        command=run_seed,
        font=("Malgun Gothic", 9)
    )
    seed_btn.pack(fill="x", pady=(0, 5))

    tk.Label(
        root,
        text="[작업 진행 상황 로그]",
        font=("Malgun Gothic", 9)
    ).pack(anchor="w", pady=(10, 0))

    text_log = scrolledtext.ScrolledText(
        root,
        height=17,
        bg="#f8f9fa",
        font=("Consolas", 9)
    )
    text_log.pack(fill="both", expand=True)

    root.after(100, poll_log)
    root.mainloop()

if __name__ == "__main__":
    build_gui()
