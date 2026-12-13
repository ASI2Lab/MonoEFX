"""Compile every local module from source in import order, in an empty directory."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os, subprocess
root = Path(__file__).resolve().parent
seen = set()

def visit(mod, build, env):
    if mod in seen:
        return
    src = Path(mod.replace(".", "/") + ".lean")
    lines = (root / src).read_text().splitlines()
    for line in lines:
        if line.startswith("import "):
            dep = line.split()[1]
            if dep == "EFX" or dep.startswith("EFX."):
                visit(dep, build, env)
    print("Compiling", src, flush=True)
    out = build / src.with_suffix(".olean")
    out.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["lean", "-t0", "-DwarningAsError=true", "-o", out, src],
                   cwd=root, env=env, check=True)
    seen.add(mod)

with TemporaryDirectory() as tmp:
    build = Path(tmp)
    env = dict(os.environ, LEAN_PATH=str(build) + os.pathsep + os.environ["LEAN_PATH"])
    visit("Audit", build, env)
    assert {p.stem for p in (root / "EFX").glob("*.lean")} == {
        s.removeprefix("EFX.") for s in seen if s.startswith("EFX.")}
    print(f"Modular build passed. {len(seen)} Lean files including Audit.lean.")
