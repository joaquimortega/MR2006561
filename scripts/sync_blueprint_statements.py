#!/usr/bin/env python3
"""Regenerate (or check) the "Lean statements" section of every blueprint module doc.

Each `blueprint/Mxx_*.md` (except M00) has a section `## N. Lean statements …` that must be a verbatim
copy of its scaffold file(s) (table FILES below).  This script rewrites that section from the files:
one ```lean block per file, the whole file verbatim; for files whose proofs are complete (PROVED),
the proofs are replaced by `…`.

Usage (from the repository root):
  python3 scripts/sync_blueprint_statements.py          # rewrite the sections
  python3 scripts/sync_blueprint_statements.py --check  # exit 1 if some section is out of date
"""
import pathlib, re, sys

root = pathlib.Path(__file__).resolve().parent.parent
LEAN = root / "MarcoMassanedaOrtega"

FILES = {
    "M01": ["Foundations/NormalFamily.lean"], "M02": ["Doubling/Basic.lean"], "M03": ["Integrals.lean"],
    "M04": ["Corona.lean"], "M05": ["Partition.lean"], "M06": ["CellPotentials.lean", "Discretization.lean"],
    "M07": ["LocalPotential.lean", "Local.lean"], "M08": ["Transfer.lean", "Regularization.lean"],
    "M09": ["Multiplier.lean", "Peak.lean"], "M10": ["TheoremC.lean"], "M11": ["TranslationsPullback.lean", "Translations.lean"],
    "M12": ["WeakLimits.lean"], "M13": ["SampInt.lean", "NoSampIntTheorem31.lean", "NoSampInt.lean"],
    "M14": ["Inclusions.lean", "Nets.lean"], "M15": ["SamplingSufficiency.lean"],
    "M16": ["SamplingNecessity.lean"], "M17": ["InterpolationSufficiency.lean"],
    "M18": ["InterpolationNecessity.lean"], "M19": ["Main.lean"], "M20": ["WeightedSpaces.lean"],
    "M21": ["Metric.lean"],
}
# Files with complete proofs (no `sorry`): the blueprint shows statements only.
PROVED = {str(f.relative_to(pathlib.Path(__file__).resolve().parent.parent / "MarcoMassanedaOrtega"))
          for f in (pathlib.Path(__file__).resolve().parent.parent / "MarcoMassanedaOrtega").rglob("*.lean")
          if "sorry" not in f.read_text()}


def elide_proofs(text: str) -> str:
    """Replace every `:= by` proof block (indented lines after it) by `  …`."""
    out, inproof = [], False
    for line in text.split("\n"):
        if inproof:
            if line == "" or line.startswith((" ", "\t")):
                continue
            inproof = False
            out.append("")
        if re.search(r":=\s*by\s*$", line):
            out.append(line)
            out.append("  …")
            inproof = True
        else:
            out.append(line)
    return "\n".join(out)


def render(mod: str, number: str) -> str:
    files = FILES[mod]
    omitted = any(f in PROVED for f in files)
    if len(files) == 1:
        title = f"## {number}. Lean statements (verbatim copy of `MarcoMassanedaOrtega/{files[0]}`" + \
            (", proofs omitted)" if omitted else ")")
    else:
        title = f"## {number}. Lean statements (verbatim copies of the scaffold files)"
    parts = [title, ""]
    for i, f in enumerate(files, 1):
        text = (LEAN / f).read_text().rstrip("\n")
        if f in PROVED:
            text = elide_proofs(text)
        if len(files) > 1:
            parts += [f"### {number}.{i} `MarcoMassanedaOrtega/{f}`", ""]
        parts += ["```lean", text, "```", ""]
    return "\n".join(parts)


def sync(check: bool) -> int:
    stale = 0
    for doc in sorted((root / "blueprint").glob("M*.md")):
        mod = doc.name[:3]
        if mod not in FILES:
            continue
        lines = doc.read_text().split("\n")
        start = next((k for k, l in enumerate(lines) if re.match(r"^## \d+\. Lean statements", l)), None)
        if start is None:
            print(f"{doc.name}: no '## N. Lean statements' section")
            stale += 1
            continue
        number = re.match(r"^## (\d+)\.", lines[start]).group(1)
        end, infence = len(lines), False
        for k in range(start + 1, len(lines)):
            if lines[k].startswith("```"):
                infence = not infence
            elif not infence and lines[k].startswith("## "):
                end = k
                break
        tail = lines[start:end]
        # keep a trailing horizontal rule, if the section had one
        rule = any(l.strip() == "---" for l in tail[-3:])
        new = render(mod, number) + ("\n---\n" if rule else "")
        old = "\n".join(lines[start:end]).rstrip("\n") + "\n"
        if old.strip() != new.strip():
            stale += 1
            print(f"{doc.name}: section {number} {'out of date' if check else 'regenerated'}")
            if not check:
                doc.write_text("\n".join(lines[:start] + new.rstrip("\n").split("\n") + [""] + lines[end:]))
    if check:
        print("OK: all Lean statements sections are verbatim copies" if stale == 0 else f"{stale} stale section(s)")
    return 1 if (check and stale) else 0


if __name__ == "__main__":
    sys.exit(sync("--check" in sys.argv))
