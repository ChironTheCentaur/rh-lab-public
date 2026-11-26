import LeanClassics.EknBound
-- Planted control for EknBound / EknBoundTable: the error lines must be exactly the planted ones.
namespace EknBoundPlant
open EknBound Real
set_option exponentiation.threshold 4000
-- P1: B[12] made 1% smaller (with its own sqrt witness): the certificate inequality fails
theorem p1 : (2 : ℝ) ^ 12 ≤ low (2290756131496 : ℕ) :=
  low_ge_of_cert (B := ((2290756131496 : ℕ) : ℝ)) (w := 1513524) (s := 19213 / 20000) (m := 12) (j := 42)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
-- P2: the m = 12 entry used for m = 13
theorem p2 : (2 : ℝ) ^ 13 ≤ low (2313663692811 : ℕ) :=
  low_ge_of_cert (B := ((2313663692811 : ℕ) : ℝ)) (w := 1521073) (s := 19213 / 20000) (m := 13) (j := 42)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
-- P3: sqrt witness one too large (w^2 > B)
theorem p3 : (2 : ℝ) ^ 12 ≤ low (2313663692811 : ℕ) :=
  low_ge_of_cert (B := ((2313663692811 : ℕ) : ℝ)) (w := 1521074) (s := 19213 / 20000) (m := 12) (j := 42)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
-- P4: exponent 8 bound claimed with one factor of |(2G)[2]| (false shape), using the true lemma
theorem p4 {G : Type*} [CommGroup G] [Finite G] (h8 : ∀ g : G, g ^ 8 = 1) :
    Nat.card G ≤ Nat.card (tors2 G) * Nat.card (tors2 (twoG G)) :=
  card_le_of_pow_eight h8
-- positive control: the true m = 12 entry is accepted
theorem pos12 : (2 : ℝ) ^ 12 ≤ low (2313663692811 : ℕ) :=
  low_ge_of_cert (B := ((2313663692811 : ℕ) : ℝ)) (w := 1521073) (s := 19213 / 20000) (m := 12) (j := 42)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
end EknBoundPlant
