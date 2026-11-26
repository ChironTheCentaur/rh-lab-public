"""Check that every README row's axiom column equals the axiom set audit.out reports for that name.

usage: python3 audit/readme_axioms.py [README.md] [audit/audit.out] [--fix]
Exit 0 only when the README row names and the audited theorem names are the same set and every
row's axioms equal the audited set. --fix rewrites the axiom column from audit.out first.
"""
import re, sys

ORDER = ["propext", "Classical.choice", "Quot.sound"]
PLANTS = {"plant_sorry", "plant_uses_axiom", "plant_indirect", "plant_clean", "plant_native"}
ROW = re.compile(r"^(\|.*\| `([^`]+)` \|.*\| BUILT, axioms = )([^|]*?)( \|\s*)$")


def audited(path):
    ax = {}
    for line in open(path, encoding="utf-8"):
        m = re.match(r"(PASS|FAIL)\s+(\S+)\s+axioms=\[(.*)\]", line)
        if m and m.group(2) not in PLANTS:
            ax[m.group(2)] = {x.strip(" '") for x in m.group(3).split(",") if x.strip(" '")}
    return ax


def render(s):
    extra = sorted(s - set(ORDER))
    names = [a for a in ORDER if a in s] + extra
    return ", ".join(names) if names else "none"


def parse(col):
    return set() if col.strip() == "none" else {x.strip() for x in col.split(",")}


def main():
    args = [a for a in sys.argv[1:] if a != "--fix"]
    readme = args[0] if args else "README.md"
    out = args[1] if len(args) > 1 else "audit/audit.out"
    ax = audited(out)
    lines = open(readme, encoding="utf-8").read().split("\n")
    seen, bad, fixed = set(), [], 0
    for i, line in enumerate(lines):
        m = ROW.match(line)
        if not m:
            continue
        name = m.group(2)
        if name in seen:
            bad.append(f"duplicate row {name}")
        seen.add(name)
        if name not in ax:
            bad.append(f"row not audited: {name}")
            continue
        if "--fix" in sys.argv and parse(m.group(3)) != ax[name]:
            lines[i] = m.group(1) + render(ax[name]) + m.group(4)
            fixed += 1
            continue
        if parse(m.group(3)) != ax[name]:
            bad.append(f"{name}: README {sorted(parse(m.group(3)))} audit {sorted(ax[name])}")
    for name in sorted(set(ax) - seen):
        bad.append(f"audited but no README row: {name}")
    if fixed:
        open(readme, "w", encoding="utf-8").write("\n".join(lines))
    for b in bad:
        print("MISMATCH", b)
    print(f"README-AXIOMS {'OK' if not bad else 'FAIL'}: {len(seen)} rows, {len(ax)} audited names, "
          f"{len(bad)} mismatches, {fixed} fixed")
    sys.exit(1 if bad else 0)


main()
