"""Generate the one-file distribution, following the actual EFX imports."""
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
sections = []
seen = set()
def visit(name):
    if name in seen:
        return
    seen.add(name)
    lines = (root / name).read_text(encoding="utf8").splitlines()
    body = []
    for line in lines:
        if not line.startswith("import "):
            body.append(line)
            continue
        mod = line.split()[1]
        if mod == "EFX" or mod.startswith("EFX."):
            visit(mod.replace(".", "/") + ".lean")
        elif mod != "Mathlib" and not mod.startswith("Mathlib."):
            raise ValueError(mod)
    sections.append("-- " + name + "\n" + "\n".join(body).strip())

visit("EFX/Spec.lean")
visit("EFX.lean")
visit("Audit.lean")
assert set(root.glob("EFX/*.lean")) <= {root / f for f in seen}
out = root / "standalone" / "EFXMonotone.lean"
out.parent.mkdir(exist_ok=True)
text = ("import Mathlib\n\n-- Complete EFX for monotone valuations, m ≤ n + 4.\n"
               "-- Generated from the modular proof by flatten.py. Load this file alone.\n\n"
               + "\n\n".join(sections) + "\n")

if sys.argv[1:] == ["--check"]:
    if text != out.read_text(encoding="utf8"):
        raise SystemExit("One-file version is out of sync. Run python3 flatten.py.")
    print("One-file version matches the modular sources and Audit.lean.")
elif not sys.argv[1:]:
    out.write_text(text, encoding="utf8")
else:
    raise SystemExit("Usage: python3 flatten.py [--check]")
