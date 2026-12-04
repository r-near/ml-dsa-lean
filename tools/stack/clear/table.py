"""The bound table of src/api_cleared.rs, read the way the crate computes it (shared by check-bound.py, derive-bounds.py and
inventory.py, so they cannot disagree about what the table says)."""
import re
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
CLEARED = REPO / "src/api_cleared.rs"
BEGIN, END = "// BEGIN GENERATED BOUNDS\n", "// END GENERATED BOUNDS\n"
ROW = re.compile(r"^    (\w+)\((.*)\) -> (.+) = ([\d_]+);$", re.M)


def text(path=CLEARED):
    return Path(path).read_text()


def margin(src):
    m = re.search(r"^pub const MARGIN: usize = (\d+) \* 1024;$", src, re.M)
    if not m:
        raise SystemExit(f"{CLEARED}: no `pub const MARGIN: usize = <n> * 1024;`")
    return int(m.group(1)) * 1024


def block(src):
    """The generated block between the markers (without them)."""
    if src.count(BEGIN) != 1 or src.count(END) != 1 or src.index(BEGIN) > src.index(END):
        raise SystemExit(f"{CLEARED}: expected exactly one `{BEGIN.strip()}` ... `{END.strip()}` block")
    return src[src.index(BEGIN) + len(BEGIN):src.index(END)]


def rows(src):
    """[(name, args, ret, bound)] in table order; bound is the envelope before MARGIN."""
    return [(n, a, r, int(b.replace("_", ""))) for n, a, r, b in ROW.findall(block(src))]


def clear_bytes(bound, m):
    """`clear_bytes` of src/api_cleared.rs: bound + MARGIN, rounded up to 8."""
    return -(-(bound + m) // 8) * 8


def clearing_sizes(src=None):
    """{name: N}, the size of the zeroed frame of each wrapper."""
    src = text() if src is None else src
    m = margin(src)
    return {n: clear_bytes(b, m) for n, _, _, b in rows(src)}
