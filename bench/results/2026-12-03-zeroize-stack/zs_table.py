#!/usr/bin/env python3
"""Tables of the A/B runs made by zsab.sh run (main against this branch, each with and without `zeroize`): ../2026-12-03-zeroize-fix/zab_table.py (same statistic
and verdict rules, see its docstring) with the cells of this comparison.

Usage: zs_table.py DIR TAG[,TAG...] A:B      e.g. zs_table.py linux pad0,pad672,pad2752 old-nc-z:new-nc-z
"""
import importlib.util
import sys
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "zab_table", Path(__file__).resolve().parent.parent / "2026-12-03-zeroize-fix" / "zab_table.py")
zt = importlib.util.module_from_spec(spec)
spec.loader.exec_module(zt)

# `verify` is public-only (not wrapped), so it is a control inside our own code as well as aws-lc-rs.
zt.CELLS = [("keygen", "ours"), ("pk-from-sk", "ours"), ("signing-key", "ours"), ("sign-det", "ours"), ("sign-hedged", "ours"),
            ("verify", "ours"), ("keygen", "aws-lc-rs"), ("sign-hedged", "aws-lc-rs"), ("verify", "aws-lc-rs")]
zt.NAMES = {**zt.NAMES, ("signing-key", "ours"): "signing_key (boxed)"}

if __name__ == "__main__":
    sys.exit(zt.main(sys.argv))
