#!/usr/bin/env bash
# Run from a checkout with the pinned Mathlib dependencies already installed.
set -euo pipefail
cd "$(dirname "$0")"
python3 flatten.py --check
out="$PWD/.lake/build/efx-audit"
mkdir -p "$out"
lake env lean --version
lake env lean -t0 -DwarningAsError=true -R standalone -o "$out/EFXMonotone.olean" \
  standalone/EFXMonotone.lean | tee "$out/axioms.log"
python3 - "$out/axioms.log" <<'PY'
from pathlib import Path
import re, sys
s = Path(sys.argv[1]).read_text()
for name in ("EFX.monotone_four", "EFX.monotone_four_real", "EFX.Board.absurdBoard"):
    m = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]",s)
    if not m or set(map(str.strip,m.group(1).split(","))) != {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("Unexpected or missing axiom list for " + name)
print("Axiom audit passed.")
PY
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; leanchecker -v EFXMonotone' _ "$out"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -t0 -DwarningAsError=true CheckRoute.lean' _ "$out"
echo 'Lean kernel replay passed.'
