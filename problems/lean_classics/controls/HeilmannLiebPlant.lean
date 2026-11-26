import LeanClassics.HeilmannLieb
-- Control for HeilmannLieb.lean: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_heilmann_lieb.sh); the positive controls after it MUST NOT.
open Complex LeanClassics.HeilmannLieb
variable {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- 1. the ratio claimed for Im x < 0 (it is then negative)
example (S : Finset V) {x : ℂ} (hx : x.im < 0) : ∀ v ∈ S, 0 < (mu G S x / mu G (S.erase v) x).im := (ne_zero_and_im_ratio_pos S hx).2
-- 2. the deletion recursion at a vertex outside S
example (S : Finset V) (v : V) (x : ℂ) : mu G S x = x * mu G (S.erase v) x - ∑ u ∈ nbr G v (S.erase v), mu G ((S.erase v).erase u) x := mu_rec S (by simp) x
-- 3. zeros claimed purely imaginary instead of real
example (S : Finset V) {x : ℂ} (h : mu G S x = 0) : x.re = 0 := heilmannLieb S h
-- 4. -1/z claimed to have negative imaginary part for Im z < 0
example {z : ℂ} (hz : z.im < 0) : (z⁻¹).im < 0 := im_inv_neg hz

-- Positive controls: the true statements, retyped
example (S : Finset V) {x : ℂ} (hx : 0 < x.im) : mu G S x ≠ 0 ∧ ∀ v ∈ S, 0 < (mu G S x / mu G (S.erase v) x).im := ne_zero_and_im_ratio_pos S hx
example (S : Finset V) {v : V} (hv : v ∈ S) (x : ℂ) : mu G S x = x * mu G (S.erase v) x - ∑ u ∈ nbr G v (S.erase v), mu G ((S.erase v).erase u) x := mu_rec S hv x
example (S : Finset V) {x : ℂ} (h : mu G S x = 0) : x.im = 0 := heilmannLieb S h
example [Fintype V] {x : ℂ} (h : mu G Finset.univ x = 0) : x.im = 0 := heilmannLieb_univ h
