import LeanClassics.MatchingSum
-- Control for MatchingSum.lean: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_matching_sum.sh); the positive controls after it MUST NOT.
open Complex LeanClassics.HeilmannLieb
variable {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- 1. the recursion with + in place of -
example (S : Finset V) {v : V} (hv : v ∈ S) (x : ℂ) : matchingSum G S x = x * matchingSum G (S.erase v) x + ∑ u ∈ nbr G v (S.erase v), matchingSum G ((S.erase v).erase u) x := matchingSum_rec S hv x
-- 2. mu claimed equal to the unsigned matching sum
example (S : Finset V) (x : ℂ) : mu G S x = ∑ M ∈ matchings G S, x ^ (unc S M).card := mu_eq_matchingSum S x
-- 3. the empty graph's matching sum claimed 0
example (x : ℂ) : matchingSum G ∅ x = 0 := matchingSum_empty x
-- 4. zeros claimed purely imaginary
example (S : Finset V) {x : ℂ} (h : matchingSum G S x = 0) : x.re = 0 := heilmannLieb_matchingSum S h

-- Positive controls: the true statements, retyped
example (S : Finset V) {v : V} (hv : v ∈ S) (x : ℂ) : matchingSum G S x = x * matchingSum G (S.erase v) x - ∑ u ∈ nbr G v (S.erase v), matchingSum G ((S.erase v).erase u) x := matchingSum_rec S hv x
example (S : Finset V) (x : ℂ) : mu G S x = ∑ M ∈ matchings G S, (-1 : ℂ) ^ M.card * x ^ (unc S M).card := mu_eq_matchingSum S x
example (x : ℂ) : matchingSum G ∅ x = 1 := matchingSum_empty x
example (S : Finset V) {x : ℂ} (h : matchingSum G S x = 0) : x.im = 0 := heilmannLieb_matchingSum S h
