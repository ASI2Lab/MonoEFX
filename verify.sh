#!/usr/bin/env bash
# Use the pinned Lake project, or read already built dependency objects from an exact checkout.
set -euo pipefail
cd "$(dirname "$0")"
case "$#" in
  0) exec lake env bash ./verify.sh --lake-env ;;
  1) test "$1" = --lake-env || exit 2 ;;
  2)
    test "$1" = --packages || exit 2
    python3 - "$2" <<'PY'
import json, sys, subprocess
from pathlib import Path
d = Path(sys.argv[1]).resolve()
for dep in json.load(open("lake-manifest.json"))["packages"]:
    p = d / dep["name"]
    rev = subprocess.check_output(["git", "-C", str(p), "rev-parse", "HEAD"], text=True).strip()
    if rev != dep["rev"] or (dep["name"] == "mathlib" and not (p / ".lake/build/lib/lean").is_dir()):
        raise SystemExit(f"Missing build or unexpected revision for {dep['name']}")
    print(dep["name"], rev)
PY
    LEAN_PATH=$(python3 - "$2" <<'PY'
from pathlib import Path
import json,os,sys
base = Path(sys.argv[1]).resolve()
print(os.pathsep.join(str(base/d["name"]/".lake/build/lib/lean") for d in json.load(open("lake-manifest.json"))["packages"]))
PY
)
    export LEAN_PATH ;;
  *) exit 2 ;;
esac
python3 flatten.py --check
lean --version
python3 - <<'PY'
import re, subprocess
from pathlib import Path
ver = Path("lean-toolchain").read_text().strip().split(":v")[-1]
if not re.search(r"version " + re.escape(ver) + r"(?:[ ,])", subprocess.check_output(["lean","--version"],text=True)):
    raise SystemExit("Unexpected Lean version")
src = Path("standalone/EFXMonotone.lean").read_text()
if re.search(r"\b(sorry|admit|sorryAx|native_decide|axiom)\b",src):
    raise SystemExit("Review forbidden proof constructs in source")
print("Proof source scan passed.")
PY
out=$(mktemp -d)
trap 'rm -f "$out/axioms.log" "$out/EFXMonotone.olean" "$out/kernel.log"; rmdir "$out" 2>/dev/null || true' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
lean -t0 -DwarningAsError=true -R standalone -o "$out/EFXMonotone.olean" \
    standalone/EFXMonotone.lean | tee "$out/axioms.log"
python3 - "$out/axioms.log" <<'PY'
from pathlib import Path
import re, sys
s = Path(sys.argv[1]).read_text()
for name in ("EFX.monotone_four", "EFX.monotone_four_real", "EFX.Board.absurdBoard",
             "EFX.Seven.lemma_three", "EFX.Seven.seven_goods", "EFX.Seven.finish_second",
             "EFX.Seven.seven_complete"):
    m = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]",s)
    if not m or set(map(str.strip,m.group(1).split(","))) != {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("Unexpected or missing axiom list for " + name)
print("Seven axiom lists checked.")
PY
leanchecker -v EFXMonotone | tee "$out/kernel.log"
grep -q '^replaying EFXMonotone$' "$out/kernel.log"
lean -t0 -DwarningAsError=true CheckRoute.lean
echo 'Lean kernel replay and dependency checks passed.'
