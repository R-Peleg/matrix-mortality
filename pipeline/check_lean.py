#!/usr/bin/env python3
"""Check generated Lean modules one at a time, each under a hard memory cap.

`lake build Proofs` would elaborate every module in parallel, and on a small machine
that runs out of memory.  This script compiles one file at a time instead, using
`lake env lean`.  Each file is run through `pipeline/capped.sh` (cgroup MemoryMax) with
Lean's own `-M` and `-j` limits, and a summary is printed at the end.

Usage:  python3 pipeline/check_lean.py Proofs/K2_*.lean [--mem 3G] [--threads 2]
"""

from __future__ import annotations

import argparse
import os
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("files", nargs="+")
    ap.add_argument("--mem", default="3G", help="hard cgroup cap per file (default 3G)")
    ap.add_argument("--threads", type=int, default=2, help="Lean elaboration threads (default 2)")
    ap.add_argument("--timeout", type=int, default=1800, help="seconds per file")
    a = ap.parse_args()

    cap = os.path.join(ROOT, "pipeline", "capped.sh")
    lean_mb = int(a.mem.rstrip("Gg")) * 1024 * 9 // 10 if a.mem[-1] in "Gg" else 2048
    failed = []
    for f in a.files:
        t = time.time()
        cmd = [cap, "lake", "env", "lean", f"-j{a.threads}", f"-M{lean_mb}", f]
        try:
            p = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=a.timeout,
                               env={**os.environ, "MEM": a.mem})
            out = p.stdout + p.stderr
            errors = [ln for ln in out.splitlines() if ": error" in ln]
            sorries = out.count("declaration uses ")  # 'sorry' or `sorry` depending on Lean version
            ok = p.returncode == 0 and not errors
            status = "ok" if ok else ("killed (memory cap)" if p.returncode in (137, -9) else "FAIL")
        except subprocess.TimeoutExpired:
            ok, status, errors, sorries = False, "timeout", [], 0
        print(f"{status:>20}  {time.time() - t:7.1f}s  sorry-decls={sorries:<5} {f}", flush=True)
        for e in errors[:5]:
            print("      " + e)
        if not ok:
            failed.append(f)
    print(f"\n{len(a.files) - len(failed)}/{len(a.files)} files ok")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
