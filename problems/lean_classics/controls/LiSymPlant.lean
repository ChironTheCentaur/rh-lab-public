import LeanClassics.LiSymmetric
-- Run: lake env lean controls/LiSymPlant.lean ; it MUST fail (type mismatch: the limit is λ_n, not λ_{n+1}).
-- control: the symmetric sums for λ_n claimed to tend to λ_{n+1}, with the proof of `tendsto_liSymSum`
-- copied verbatim.
open Filter Topology LeanClassics.Li
theorem plant_tendsto_liSymSum_shifted (n : ℕ) :
    Tendsto (liSymSum n) atTop (𝓝 (liCoeff (n + 1) : ℂ)) := by
  have h : Tendsto (fun T => ∑ ρ ∈ window T, mult ρ * term n ρ.1) atTop (𝓝 (liCoeff n)) :=
    (hasSum_li n).comp tendsto_window
  have h2 := (Complex.continuous_ofReal.tendsto _).comp h
  refine h2.congr fun T => ?_
  simp only [Function.comp_apply]
  rw [liSymSum_eq_ofReal]
