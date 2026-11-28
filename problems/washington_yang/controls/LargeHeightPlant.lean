import WashingtonYang.LargeHeight
open Real WashingtonYang
-- PLANTED: each example states a mutated claim and must FAIL; errors expected at lines {6, 9, 11, 14, 21}.
-- 1. the main theorem at Robin's cutoff 74500 (W2 proves it only from 100000)
example (hRH : RiemannHypothesis) {n : ℕ} (hodd : Odd n) (hH : 74500 ≤ Real.log (n : ℝ)) : OddIneq n :=
  oddIneq_of_RH_large_log hRH hodd hH
-- 2. the main theorem for even n
example (hRH : RiemannHypothesis) {n : ℕ} (hodd : Even n) (hH : 100000 ≤ Real.log (n : ℝ)) : OddIneq n :=
  oddIneq_of_RH_large_log hRH hodd hH
-- 3. the Mertens summand at 2 with the sign flipped
example : Mertens.M_eq_summand 2 = Real.log 2 - 1 / 2 := mertens_summand_two
-- 4. the coefficient lemma at 74500
example {H : ℝ} (hH : 74500 ≤ H) : Robin1984.robinMertensWeightedScalar H + 2 * Real.log 2 / (H * Real.log H) <
    (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * Inv.inv (Real.log H)) := mertensScalar_add_two_slot_lt hH
-- 5. the slot p = 2 credited with the full 1/2 (no 2 log 2/(H log H) loss)
example {H : ℝ} (hH : 4 ≤ H) :
    Robin1984.robinExponentLogProxy H ((2 : ℕ) : ℝ) 0 +
        (if ((2 : ℕ) : ℝ) ≤ H / 2 then
          min (Real.log ((2 : ℕ) : ℝ) / (H * Real.log H)) ((Inv.inv ((2 : ℕ) : ℝ))^2) else 0) + 1 / 2 ≤
      (if ((2 : ℕ) : ℝ) ≤ H then 1 / ((2 : ℕ) : ℝ) - Real.log ((2 : ℕ) : ℝ) / (H * Real.log H) else 0) :=
  proxy_plus_cost_two_le hH
