import ConnesCvS.EntryBoxRows1
import ConnesCvS.EntryBoxRows2
import ConnesCvS.EntryBoxRows3

/-!
# The x = 2, N = 20 statement with no hypothesis (chain step L3d part 3)

`hbox_x2` is `hbox` of `ClosingX2.zero_sum_neg_of_box`: every entry of `Bre (log 2)` lies within `2^-20` of the
certified centre `ent M0 i j / 2^40`. `zero_sum_neg_x2` is `zero_sum_neg_of_box` with that hypothesis discharged.
-/

open Real

namespace ConnesCvS.EntryBox

open PsdCert WeilX2N20 ClosingX2 WeilBilinear EntryClosed SineForm Autocorr

lemma entOK_all {n m : ℕ} (hn : n ≤ 20) (hm : m ≤ 20) : entOK n m = true := by
  interval_cases n
  · exact entOK_of_row row_0 hm
  · exact entOK_of_row row_1 hm
  · exact entOK_of_row row_2 hm
  · exact entOK_of_row row_3 hm
  · exact entOK_of_row row_4 hm
  · exact entOK_of_row row_5 hm
  · exact entOK_of_row row_6 hm
  · exact entOK_of_row row_7 hm
  · exact entOK_of_row row_8 hm
  · exact entOK_of_row row_9 hm
  · exact entOK_of_row row_10 hm
  · exact entOK_of_row row_11 hm
  · exact entOK_of_row row_12 hm
  · exact entOK_of_row row_13 hm
  · exact entOK_of_row row_14 hm
  · exact entOK_of_row row_15 hm
  · exact entOK_of_row row_16 hm
  · exact entOK_of_row row_17 hm
  · exact entOK_of_row row_18 hm
  · exact entOK_of_row row_19 hm
  · exact entOK_of_row row_20 hm

/-- **Every entry of the x = 2, N = 20 matrix lies in its box.** -/
theorem hbox_x2 : ∀ i j : Fin 21, |Bre (Real.log 2) i j - ent M0 i j / (1099511627776 : ℕ)| ≤
    (1048576 : ℕ) / (1099511627776 : ℕ) := by
  intro i j
  have h := entry_box (Nat.le_of_lt_succ i.2) (Nat.le_of_lt_succ j.2) (entOK_all (Nat.le_of_lt_succ i.2) (Nat.le_of_lt_succ j.2))
  have e : Bre (Real.log 2) i j = 4 / Real.log 2 * Bclosed i j := by
    simp only [Bre, Matrix.of_apply, Bent_log2_closed, Complex.ofReal_re]
  rw [e]; exact h

/-- **The x = 2, N = 20 statement, with no hypothesis**: `zero_sum_neg_of_box` applied to `hbox_x2`. -/
theorem zero_sum_neg_x2 :
    ∃ a : ℕ → ℝ, SymmDecreasing (cut (Real.log 2) (cosPoly (Real.log 2) 20 a)) ∧
      0 < cosPoly (Real.log 2) 20 a 0 ∧
      ∀ t : ℝ, 0 < t → sin (t * (Real.log 2 / 2)) ≠ 0 →
        ∫ y in (-(Real.log 2 / 2))..(Real.log 2 / 2), cosPoly (Real.log 2) 20 a y * cos (t * y) = 0 →
        (∀ ρ ∈ Zeta23.zetaZeroConfig.carrier, Zeta23.gammaOf ρ ^ 2 - (t : ℂ) ^ 2 ≠ 0) →
        (∑' ρ : Zeta23.zetaZeroConfig.carrier, (Zeta23.zetaZeroConfig.mult ρ : ℂ) *
          (Transform.ft (cut (Real.log 2) (cosPoly (Real.log 2) 20 a)) (Zeta23.gammaOf ρ) ^ 2 /
            (Zeta23.gammaOf ρ ^ 2 - (t : ℂ) ^ 2))).re < 0 :=
  zero_sum_neg_of_box hbox_x2

end ConnesCvS.EntryBox
