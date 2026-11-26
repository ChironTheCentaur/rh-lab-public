import LeanClassics.ThmDNamed
-- Control for ThmDNamed: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_thmd_named.sh); the positive controls after it MUST NOT.
open Zeta23 LeanClassics.ThmD

-- 1. counting inequality with 3 N_s (false at m = 1)
example (T : ℝ) : 3 * (Nsimple T : ℤ) ≤ (Nstar T : ℤ) - 5 * (N T : ℤ) + 6 * (Ndist 0 T : ℤ) := two_Nsimple_le T
-- 2. distinct share with 6 in place of 5
example (c s : ℝ) (h1 : LeAsymp (fun T => (Nstar T : ℝ)) (fun T => (N T : ℝ)) c) (h2 : GeAsymp (fun T => (Nsimple T : ℝ)) (fun T => (N T : ℝ)) s) : GeAsymp (fun T => (Ndist 0 T : ℝ)) (fun T => (N T : ℝ)) ((2 * s + 6 - c) / 6) := distinct_share_of_bounds c s h1 h2
-- 3. Theorem D with 19/26 in place of 19/27
example (hL8 : CGdLLemma8) (hBHB : BuiHeathBrown) (hRH : RiemannHypothesis) (f : ℝ → ℝ) (hf : InALP f) (c : ℝ) (hZ : Zfun f ≤ c) : GeAsymp (fun T => (Ndist 0 T : ℝ)) (fun T => (N T : ℝ)) ((2 * (19 / 26) + 5 - c) / 6) := (thmD_of_named hL8 hBHB hRH f hf c hZ).2
-- 4. Theorem D's N* bound below c
example (hL8 : CGdLLemma8) (hBHB : BuiHeathBrown) (hRH : RiemannHypothesis) (f : ℝ → ℝ) (hf : InALP f) (c : ℝ) (hZ : Zfun f ≤ c) : LeAsymp (fun T => (Nstar T : ℝ)) (fun T => (N T : ℝ)) (c - 1) := (thmD_of_named hL8 hBHB hRH f hf c hZ).1
-- 5. Theorem D without Bui-Heath-Brown
example (hL8 : CGdLLemma8) (hRH : RiemannHypothesis) (f : ℝ → ℝ) (hf : InALP f) (c : ℝ) (hZ : Zfun f ≤ c) : GeAsymp (fun T => (Ndist 0 T : ℝ)) (fun T => (N T : ℝ)) ((2 * (19 / 27) + 5 - c) / 6) := (thmD_of_named hL8 (by assumption) hRH f hf c hZ).2
-- 6. Theorem D without CGdL Lemma 8
example (hBHB : BuiHeathBrown) (hRH : RiemannHypothesis) (f : ℝ → ℝ) (hf : InALP f) (c : ℝ) (hZ : Zfun f ≤ c) : LeAsymp (fun T => (Nstar T : ℝ)) (fun T => (N T : ℝ)) c := (thmD_of_named (by assumption) hBHB hRH f hf c hZ).1

-- Positive controls: the true statements, retyped, are accepted.
example (T : ℝ) : 2 * (Nsimple T : ℤ) ≤ (Nstar T : ℤ) - 5 * (N T : ℤ) + 6 * (Ndist 0 T : ℤ) := two_Nsimple_le T
example (c s : ℝ) (h1 : LeAsymp (fun T => (Nstar T : ℝ)) (fun T => (N T : ℝ)) c) (h2 : GeAsymp (fun T => (Nsimple T : ℝ)) (fun T => (N T : ℝ)) s) : GeAsymp (fun T => (Ndist 0 T : ℝ)) (fun T => (N T : ℝ)) ((2 * s + 5 - c) / 6) := distinct_share_of_bounds c s h1 h2
example (hL8 : CGdLLemma8) (hBHB : BuiHeathBrown) (hRH : RiemannHypothesis) (f : ℝ → ℝ) (hf : InALP f) (c : ℝ) (hZ : Zfun f ≤ c) : LeAsymp (fun T => (Nstar T : ℝ)) (fun T => (N T : ℝ)) c ∧ GeAsymp (fun T => (Ndist 0 T : ℝ)) (fun T => (N T : ℝ)) ((2 * (19 / 27) + 5 - c) / 6) := thmD_of_named hL8 hBHB hRH f hf c hZ
