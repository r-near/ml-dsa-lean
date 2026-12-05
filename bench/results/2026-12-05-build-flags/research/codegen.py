#!/usr/bin/env python3
"""Per-function instruction statistics of ml-dsa-lean's code in xbench binaries (one per build variant).

Usage: codegen.py DIR VARIANT...        reads DIR/xbench-VARIANT, writes DIR/fn-VARIANT.tsv and prints a summary
       codegen.py dump DIR VARIANT FN   prints the disassembly of the functions whose demangled name contains FN

Needs objdump (LLVM or GNU) and rustfilt on PATH."""
import collections, re, subprocess, sys

def disasm(path):
    out = subprocess.run(["objdump", "-d", "--no-show-raw-insn", "-M", "att", path], capture_output=True, text=True).stdout
    fns, cur = {}, None
    for line in out.splitlines():
        m = re.match(r"^[0-9a-f]+ <(.+)>:$", line)
        if m:
            cur = m.group(1) if "ml_dsa_lean" in m.group(1) else None
            if cur:
                fns[cur] = []
            continue
        if cur and "\t" in line:
            parts = line.split("\t")
            ins = parts[1].strip() if len(parts) > 1 else ""
            if ins:
                fns[cur].append(ins + ("\t" + parts[2].strip() if len(parts) > 2 else ""))
    names = list(fns)
    dem = subprocess.run(["rustfilt"], input="\n".join(names), capture_output=True, text=True).stdout.splitlines()
    return {re.sub(r"::h[0-9a-f]{16}$", "", d): fns[n] for n, d in zip(names, dem)}

def stats(ins):
    mn = collections.Counter(i.split("\t")[0].split()[0] for i in ins)
    spill = sum(1 for i in ins if "(%rsp)" in i and i.split()[0] in ("movdqa", "movaps", "movdqu", "movups", "vmovdqa", "vmovaps", "vmovdqu", "vmovups"))
    return mn, spill

KEYS = ["pmuludq", "pmuldq", "pmulld", "pmulhw", "pshufd", "pblendvb", "blendvps", "pblendw", "pshufb", "punpckldq", "punpckhdq",
        "punpcklqdq", "punpckhqdq", "shufps", "psrlq", "psllq", "psrad", "psrld", "paddd", "psubd", "pand", "pandn", "por", "pxor",
        "pcmpgtd", "pcmpeqd", "pminsd", "pmaxsd", "pminud", "pabsd", "movdqa", "movaps", "pternlogd", "rorx", "andn"]

def norm(m):
    return m[1:] if m.startswith("v") and m[1:] in KEYS else m

def main(a):
    if a[1] == "dump":
        fns = disasm(f"{a[2]}/xbench-{a[3]}")
        for n, ins in fns.items():
            if a[4] in n:
                print(f"## {n} ({len(ins)} instructions)")
                print("\n".join(ins))
        return
    d = a[1]
    for v in a[2:]:
        fns = disasm(f"{d}/xbench-{v}")
        with open(f"{d}/fn-{v}.tsv", "w") as f:
            f.write("function\tinsns\tvex\tspill_stores\t" + "\t".join(KEYS) + "\n")
            tot = collections.Counter(); n = 0
            for name, ins in sorted(fns.items()):
                mn, spill = stats(ins)
                k = collections.Counter()
                for m, c in mn.items():
                    k[norm(m)] += c
                vex = sum(c for m, c in mn.items() if m.startswith("v") and m not in ("vzeroupper",))
                f.write(f"{name}\t{len(ins)}\t{vex}\t{spill}\t" + "\t".join(str(k[x]) for x in KEYS) + "\n")
                tot += k; n += len(ins)
        print(f"{v}: {len(fns)} functions, {n} instructions; " + " ".join(f"{x}={tot[x]}" for x in KEYS if tot[x]))

if __name__ == "__main__":
    main(sys.argv)
