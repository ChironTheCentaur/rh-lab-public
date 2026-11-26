#!/usr/bin/env python3
"""Regenerate controls/StatementPlant.lean (real proofs on FALSE statements: each must go red) and
controls/StatementPlantTrue.lean (the same proofs on the true statements: must compile), by copying each
theorem's text from the package source and applying one substitution to its statement.
Run from the package root."""
import pathlib, re
root = pathlib.Path(__file__).resolve().parent.parent
PLANTS = [  # (file, theorem, old, new): `new` makes the statement false
    ("SpeiserLM/RealPart.lean", "pair_nonneg", "(hc : h ^ 2 ≤ x ^ 2 + y ^ 2)", "(hc : 0 ≤ x)"),
    ("SpeiserLM/RealPart.lean", "pair_ge", "-(32 * x / h ^ 2) ≤", "-(x / h ^ 2) ≤"),
    ("SpeiserLM/RealPart.lean", "re_gammaPart_ge", "Real.log (|s.im| / 2) - 7 / 2", "Real.log (|s.im| / 2) + 7 / 2"),
    ("SpeiserLM/Basic.lean", "Psi_eq_neg_chiFE_mul", "Psi s = -chiFE s *", "Psi s = chiFE s *"),
    ("SpeiserLM/Clear.lean", "eventually_log_lt", "1 + C * Real.log (2 * T + 5) < T", "1 + C * (2 * T + 5) < T"),
]
def block(text, name):
    lines = text.splitlines()
    i = next(k for k, l in enumerate(lines) if re.match(rf"theorem {re.escape(name)}\b", l))
    j = i + 1
    while j < len(lines) and lines[j].strip() and not re.match(r"(theorem|lemma|def|/--|/-!|end |open |@\[)", lines[j]):
        j += 1
    return "\n".join(lines[i:j])
hdr = ["import SpeiserLM", "", "open Complex Set Filter Topology MeasureTheory", "open scoped ComplexConjugate", "",
       "noncomputable section", "", "namespace SpeiserLM", "",
       "open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.Hardy Zeta23.XiPrime.ZeroCount Zeta23.Analytic", ""]
plant, true_ = list(hdr), list(hdr)
for f, name, old, new in PLANTS:
    b = block((root / f).read_text(), name)
    head = b.split(":= by")[0]
    assert head.count(old) == 1, (name, old)
    b = b.replace(f"theorem {name}", f"theorem {name}_plant", 1)
    true_ += [b, ""]
    plant += [b.replace(old, new, 1), ""]
for L in (plant, true_):
    L += ["end SpeiserLM", ""]
(root / "controls/StatementPlant.lean").write_text("\n".join(plant))
(root / "controls/StatementPlantTrue.lean").write_text("\n".join(true_))
print(len(PLANTS), "plants")
