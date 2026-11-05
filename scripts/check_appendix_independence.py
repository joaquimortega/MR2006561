#!/usr/bin/env python3
"""Check that the Appendix (M22) is a proof of Theorem 18 independent of Theorem 17.

The import closure of `MarcoMassanedaOrtega.Appendix` must not contain the modules that build or
use the multiplier of Theorem 17 (`Multiplier`, `Peak`, `TheoremC`).  Exit code 1 otherwise.

Usage: python3 scripts/check_appendix_independence.py [ROOT_DIR]
"""
import pathlib, re, sys

root = pathlib.Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parent.parent
FORBIDDEN = {"MarcoMassanedaOrtega.Multiplier", "MarcoMassanedaOrtega.Peak", "MarcoMassanedaOrtega.TheoremC"}
START = "MarcoMassanedaOrtega.Appendix"
imp_re = re.compile(r"^(?:public\s+)?import\s+(\S+)", re.M)


def imports(mod: str) -> list:
    path = root / (mod.replace(".", "/") + ".lean")
    if not path.exists():  # Mathlib or another package
        return []
    return imp_re.findall(path.read_text())


seen, todo, parent = {START}, [START], {}
while todo:
    m = todo.pop()
    for n in imports(m):
        if n not in seen:
            seen.add(n)
            parent[n] = m
            todo.append(n)

bad = sorted(seen & FORBIDDEN)
for b in bad:
    chain, x = [b], b
    while x in parent:
        x = parent[x]
        chain.append(x)
    print("FORBIDDEN import:", " <- ".join(chain))
local = sorted(m for m in seen if m.startswith("MarcoMassanedaOrtega"))
print(f"{START}: {len(local)} project modules in the import closure")
if bad:
    sys.exit(1)
print("OK: independent of Multiplier, Peak and TheoremC")
