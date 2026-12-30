#!/usr/bin/env python3
"""Master verification runner: runs Python checks and ends with ALL PASS."""
import subprocess
import sys
from pathlib import Path

CODE_DIR = Path(__file__).resolve().parent


def main():
    for script in ("verify.py", "crosscheck.py"):
        r = subprocess.run([sys.executable, "-I", str(CODE_DIR / script)], check=False)
        if r.returncode != 0:
            print(f"FAIL: {script} failed", file=sys.stderr)
            return r.returncode
    print("ALL PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
