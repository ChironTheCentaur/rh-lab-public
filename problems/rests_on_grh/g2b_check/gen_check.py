"""G2b: is RestsOnGRH.exists_siegel_constant_onGRH superseded by RhSiegel.exists_siegel_constant (siegel_zeros, no grh-lean)?

The two live in different workspaces (rests_on_grh: lean_classics, Lean 4.35.0, Mathlib 56a00585; siegel_zeros:
openai/math fd4aeeb2, Lean 4.34.1, Mathlib d13f23b7), so one file cannot import both. Two checks instead:

  1. TEXT: the statement (binders through the type, up to `:=`) of each theorem is cut from its source file and
     compared after whitespace normalisation; also against qrh1_uncond's LeanClassics.SiegelUncond.exists_siegel_constant.
  2. ELABORATION: G2bCheck.lean, for the openai/math workspace, states the _onGRH statement cut verbatim from
     GRHSide.lean (same `open Complex`) and proves it by `RhSiegel.exists_siegel_constant hε`. --plant writes
     G2bPlant.lean with `≤` flipped to `≥`, which must FAIL.

usage: python3 gen_check.py REPO [--plant] [--ongrh FILE]
  writes the .lean to stdout, the text verdict to stderr; exit 1 on a text mismatch. --ongrh FILE reads the _onGRH
  statement from FILE instead of REPO's GRHSide.lean (which no longer has it once retired): e.g.
  `git show 25eae764:problems/rests_on_grh/RestsOnGRH/GRHSide.lean > /tmp/GRHSide_old.lean`.
"""
import re, sys
repo = sys.argv[1]
plant = "--plant" in sys.argv
ongrh = sys.argv[sys.argv.index("--ongrh") + 1] if "--ongrh" in sys.argv else None
SRC = {
    "onGRH": ("problems/rests_on_grh/RestsOnGRH/GRHSide.lean", "exists_siegel_constant_onGRH"),
    "rhsiegel": ("problems/siegel_zeros/RhSiegel/AllCharacters.lean", "exists_siegel_constant"),
    "qrh1_uncond": ("problems/qrh1_uncond/QRH1Uncond/SiegelUncond.lean", "exists_siegel_constant"),
}
def cut(path, name):
    f = ongrh if (ongrh and name.endswith("_onGRH")) else f"{repo}/{path}"
    src = open(f, encoding="utf-8").read()
    m = re.findall(rf"^theorem {re.escape(name)}(.*?) :=", src, flags=re.M | re.S)
    assert len(m) == 1, (path, name, len(m))
    return m[0]
norm = lambda s: " ".join(s.split())
stmts = {k: cut(*v) for k, v in SRC.items()}
ok = True
for k in ("rhsiegel", "qrh1_uncond"):
    same = norm(stmts[k]) == norm(stmts["onGRH"])
    ok &= same
    print(f"TEXT {'EQUAL' if same else 'DIFFER'}: {SRC[k][1]} ({SRC[k][0]}) vs exists_siegel_constant_onGRH", file=sys.stderr)
print(f"normalised statement: {norm(stmts['onGRH'])}", file=sys.stderr)
s = stmts["onGRH"]
# text-check control: the flipped statement must compare DIFFERENT (so EQUAL above is not vacuous)
assert norm(s.replace("≤ ‖", "≥ ‖")) != norm(stmts["rhsiegel"]), "text compare cannot fail"
if plant:
    assert s.count("≤ ‖") == 1
    s = s.replace("≤ ‖", "≥ ‖")
name = "exists_siegel_constant_plant" if plant else "exists_siegel_constant_free"
out = ["import OAI.RhSiegel", "", "open Complex", "", "namespace G2bCheck", "",
       f"theorem {name}{s} :=", "  RhSiegel.exists_siegel_constant hε", "", "end G2bCheck", ""]
if not plant:
    out += [f"#print axioms G2bCheck.{name}", ""]
sys.stdout.write("\n".join(out))
sys.exit(0 if ok or plant else 1)
