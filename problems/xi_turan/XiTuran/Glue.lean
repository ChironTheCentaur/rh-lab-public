import XiTuran.Cells

/-! `listOK_sound` restated with the end points read off the list, for gluing certificate pieces. -/

open Set

namespace XiTuran

open LeanCert.Core

theorem listOK_sound' {F F' : ℝ → ℝ} {FI dFI : IntervalRat → IntervalRat}
    (hd : ∀ u, HasDerivAt F (F' u) u) (hF : Encl F FI) (hF' : Encl F' dFI) {l : List ℚ}
    (h : listOK FI dFI l = true) {a b : ℚ} (ha : l.head? = some a) (hb : l.getLast? = some b)
    (hab : a < b) : ∀ u ∈ Icc (a : ℝ) b, F u < 0 := by
  match l, ha, hb, h with
  | [], ha, _, _ => simp at ha
  | [c], ha, hb, _ => simp at ha hb; subst ha; subst hb; exact absurd hab (lt_irrefl _)
  | c :: d :: rest, ha, hb, h =>
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    have e : (d :: rest).getLast (List.cons_ne_nil _ _) = b := by
      rw [List.getLast?_cons_cons] at hb
      rw [List.getLast?_eq_getLast (List.cons_ne_nil _ _)] at hb
      exact Option.some.inj hb
    have := listOK_sound hd hF hF' c d rest h
    rwa [e] at this

end XiTuran
