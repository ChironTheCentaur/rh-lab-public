/-
**The lattice-point count `GeometricCount`, proved** (idoneal full chain, session F8: part (B)).

* `exists_coprime_value` (Cox, Lemma 2.25): a primitive form takes a value coprime to M at a primitive vector.
  Explicit: x = ∏ p (p ∣ M, p ∣ a, p ∤ c), y = ∏ p (p ∣ M, p ∤ a); no CRT.
* `gcd_form_iff_gcd_linear`: for (a, 2β, c) with β² − ac = −n and gcd(a, 4n) = 1, Q(v) is coprime to 4n iff
  ℓ(v) = a x + (β + n) y is.
* `card_good_residues`: #{w ∈ (ℤ/g)² : a w₁ + k w₂ a unit} = g·φ(g) for a a unit.
* `card_split_residues`, `tendsto_card_coset`: count coset by coset with the shifted ellipse count.
* `tendsto_coprime_count`: for every primitive positive definite form of disc −4n,
  #{v : Q(v) ≤ N, gcd(Q(v), 4n) = 1}/N → (φ(4n)/4n)·2π/√(4n). Change variables by γ ∈ SL₂(ℤ) to make a coprime
  to 4n.
* `geometricCount n : IdonealDirichlet.GeometricCount n`: the regrouping Σ_{m ≤ N} coprimeRep n m = Σ over the
  finitely many reduced forms of these counts.
* `dirichletLower_of_repLower`, `idoneal_mem_list65_of_repLower`: the class number input is now (A) `RepLower` only.
-/
import LeanClassics.IdonealEllipse
import LeanClassics.IdonealDirichlet

noncomputable section

namespace LeanClassics.IdonealGeom

theorem prime_dvd_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {p : ℕ} (hp : p.Prime) :
    (p : ℤ) ∣ ∏ q ∈ S, (q : ℤ) ↔ p ∈ S := by
  constructor
  · intro h
    have h' : p ∣ ∏ q ∈ S, q := by
      rw [← Int.natCast_dvd_natCast]; push_cast; exact h
    obtain ⟨q, hq, hpq⟩ := (Nat.Prime.prime hp).exists_mem_finset_dvd h'
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hS q hq)).mp hpq]
  · intro h
    exact Finset.dvd_prod_of_mem _ h

/-- **Cox, Lemma 2.25**: a primitive form ax² + bxy + cy² takes a value coprime to M at a primitive vector.
x = ∏ p (p ∣ M, p ∣ a, p ∤ c), y = ∏ p (p ∣ M, p ∤ a). -/
theorem not_dvd_all_of_primitive {a b c : ℤ} (hprim : Int.gcd (Int.gcd a b) c = 1) {p : ℕ} (hp : p.Prime)
    (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) (hc : (p : ℤ) ∣ c) : False := by
  have h1 : (p : ℤ) ∣ ((Int.gcd a b : ℕ) : ℤ) := Int.dvd_coe_gcd ha hb
  have h2 : (p : ℤ) ∣ ((Int.gcd (Int.gcd a b) c : ℕ) : ℤ) := Int.dvd_coe_gcd h1 hc
  rw [hprim] at h2
  exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h2)

/-- **Cox, Lemma 2.25**: a primitive form ax² + bxy + cy² takes a value coprime to M ≠ 0 at a primitive vector.
x = ∏ p (p ∣ M, p ∣ a, p ∤ c), y = ∏ p (p ∣ M, p ∤ a). -/
theorem exists_coprime_value (a b c : ℤ) (hprim : Int.gcd (Int.gcd a b) c = 1) (M : ℕ) (hM : M ≠ 0) :
    ∃ x y : ℤ, Int.gcd x y = 1 ∧ Int.gcd (a * x ^ 2 + b * x * y + c * y ^ 2) M = 1 := by
  classical
  set SX : Finset ℕ := M.primeFactors.filter (fun p : ℕ => (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ c)
  set SY : Finset ℕ := M.primeFactors.filter (fun p : ℕ => ¬ (p : ℤ) ∣ a)
  have hSX : ∀ q ∈ SX, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hSY : ∀ q ∈ SY, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  set x := ∏ q ∈ SX, (q : ℤ)
  set y := ∏ q ∈ SY, (q : ℤ)
  refine ⟨x, y, ?_, ?_⟩
  · show Nat.Coprime x.natAbs y.natAbs
    refine Nat.coprime_of_dvd fun k hk hkx hky => ?_
    rw [← Int.natCast_dvd, prime_dvd_prod_primes hSX hk] at hkx
    rw [← Int.natCast_dvd, prime_dvd_prod_primes hSY hk] at hky
    exact (Finset.mem_filter.mp hky).2 (Finset.mem_filter.mp hkx).2.1
  · show Nat.Coprime (a * x ^ 2 + b * x * y + c * y ^ 2).natAbs (M : ℤ).natAbs
    rw [Int.natAbs_natCast]
    refine Nat.coprime_of_dvd fun p hp hpQ hpM => ?_
    rw [← Int.natCast_dvd] at hpQ
    have hpP : (p : ℤ) ∣ (p : ℤ) := dvd_refl _
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpM, hM⟩
    by_cases ha : (p : ℤ) ∣ a
    · by_cases hc : (p : ℤ) ∣ c
      · have hx : ¬ (p : ℤ) ∣ x := by
          rw [prime_dvd_prod_primes hSX hp]; intro h; exact (Finset.mem_filter.mp h).2.2 hc
        have hy : ¬ (p : ℤ) ∣ y := by
          rw [prime_dvd_prod_primes hSY hp]; intro h; exact (Finset.mem_filter.mp h).2 ha
        have hbxy : (p : ℤ) ∣ b * x * y := by
          have : b * x * y = (a * x ^ 2 + b * x * y + c * y ^ 2) - a * x ^ 2 - c * y ^ 2 := by ring
          rw [this]
          exact ((hpQ.sub (dvd_mul_of_dvd_left ha _)).sub (dvd_mul_of_dvd_left hc _))
        rcases hprime.dvd_or_dvd hbxy with h | h
        · rcases hprime.dvd_or_dvd h with h' | h'
          · exact not_dvd_all_of_primitive hprim hp ha h' hc
          · exact hx h'
        · exact hy h
      · have hx : (p : ℤ) ∣ x := by
          rw [prime_dvd_prod_primes hSX hp]; exact Finset.mem_filter.mpr ⟨hmem, ha, hc⟩
        have hy : ¬ (p : ℤ) ∣ y := by
          rw [prime_dvd_prod_primes hSY hp]; intro h; exact (Finset.mem_filter.mp h).2 ha
        have hcy : (p : ℤ) ∣ c * y ^ 2 := by
          have : c * y ^ 2 = (a * x ^ 2 + b * x * y + c * y ^ 2) - x * (a * x + b * y) := by ring
          rw [this]
          exact hpQ.sub (dvd_mul_of_dvd_left hx _)
        rcases hprime.dvd_or_dvd hcy with h | h
        · exact hc h
        · exact hy (hprime.dvd_of_dvd_pow h)
    · have hy : (p : ℤ) ∣ y := by
        rw [prime_dvd_prod_primes hSY hp]; exact Finset.mem_filter.mpr ⟨hmem, ha⟩
      have hx : ¬ (p : ℤ) ∣ x := by
        rw [prime_dvd_prod_primes hSX hp]; intro h; exact ha (Finset.mem_filter.mp h).2.1
      have hax : (p : ℤ) ∣ a * x ^ 2 := by
        have : a * x ^ 2 = (a * x ^ 2 + b * x * y + c * y ^ 2) - y * (b * x + c * y) := by ring
        rw [this]
        exact hpQ.sub (dvd_mul_of_dvd_left hy _)
      rcases hprime.dvd_or_dvd hax with h | h
      · exact ha h
      · exact hx (hprime.dvd_of_dvd_pow h)

/-- Coprimality to M only depends on which primes dividing M divide the number. -/
theorem gcd_eq_one_iff_of_prime_dvd_iff {X Y : ℤ} {M : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ M → ((p : ℤ) ∣ X ↔ (p : ℤ) ∣ Y)) :
    Int.gcd X M = 1 ↔ Int.gcd Y M = 1 := by
  show Nat.Coprime X.natAbs (M : ℤ).natAbs ↔ Nat.Coprime Y.natAbs (M : ℤ).natAbs
  rw [Int.natAbs_natCast]
  constructor
  · intro hX
    refine Nat.coprime_of_dvd fun p hp hpY hpM => ?_
    rw [← Int.natCast_dvd, ← h p hp hpM, Int.natCast_dvd] at hpY
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one (hX ▸ Nat.dvd_gcd hpY hpM))
  · intro hY
    refine Nat.coprime_of_dvd fun p hp hpX hpM => ?_
    rw [← Int.natCast_dvd, h p hp hpM, Int.natCast_dvd] at hpX
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one (hY ▸ Nat.dvd_gcd hpX hpM))

/-- **The linear form criterion.** For a form (a, 2β, c) with β² − ac = −n and gcd(a, 4n) = 1, the value Q(x, y) is
coprime to 4n iff ℓ(x, y) = a x + (β + n) y is: aQ = (ax + βy)² + n y², so mod an odd p ∣ n, p ∣ aQ ⟺ p ∣ ax + βy,
and mod 2, u² ≡ u gives aQ ≡ ℓ. -/
theorem gcd_form_iff_gcd_linear {a β c : ℤ} {n : ℕ} (hdisc : β ^ 2 - a * c = -(n : ℤ))
    (ha : Int.gcd a (4 * n : ℕ) = 1) (x y : ℤ) :
    Int.gcd (a * x ^ 2 + 2 * β * x * y + c * y ^ 2) (4 * n : ℕ) = 1 ↔
      Int.gcd (a * x + (β + n) * y) (4 * n : ℕ) = 1 := by
  apply gcd_eq_one_iff_of_prime_dvd_iff
  intro p hp hpM
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpa : ¬ (p : ℤ) ∣ a := by
    intro hpa
    have h1 : (p : ℤ) ∣ ((Int.gcd a (4 * n : ℕ) : ℕ) : ℤ) :=
      Int.dvd_coe_gcd hpa (by exact_mod_cast hpM)
    rw [ha] at h1
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1)
  have hkey : a * (a * x ^ 2 + 2 * β * x * y + c * y ^ 2) = (a * x + β * y) ^ 2 + n * y ^ 2 := by
    linear_combination (-y ^ 2) * hdisc
  have hQ : (p : ℤ) ∣ a * x ^ 2 + 2 * β * x * y + c * y ^ 2 ↔
      (p : ℤ) ∣ (a * x + β * y) ^ 2 + n * y ^ 2 := by
    rw [← hkey]
    exact ⟨fun h => dvd_mul_of_dvd_right h _, fun h => (hprime.dvd_or_dvd h).resolve_left hpa⟩
  rw [hQ]
  by_cases h2 : p = 2
  · subst h2
    have hpar : (2 : ℤ) ∣ ((a * x + β * y) ^ 2 + n * y ^ 2) - (a * x + (β + n) * y) := by
      have e : ((a * x + β * y) ^ 2 + n * y ^ 2) - (a * x + (β + n) * y)
          = (a * x + β * y) * (a * x + β * y - 1) + n * (y * (y - 1)) := by ring
      rw [e]
      exact dvd_add (Int.even_mul_pred_self (a * x + β * y)).two_dvd
        (dvd_mul_of_dvd_right (Int.even_mul_pred_self y).two_dvd _)
    constructor
    · intro h; have := h.sub hpar; simpa using this
    · intro h; have := h.add hpar; simpa using this
  · have hpn : (p : ℤ) ∣ n := by
      have hodd : p ∣ n := by
        rcases (Nat.Prime.dvd_mul hp).mp hpM with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
            (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by norm_num; exact h))) h2
        · exact h
      exact_mod_cast hodd
    have e1 : (p : ℤ) ∣ (a * x + β * y) ^ 2 + n * y ^ 2 ↔ (p : ℤ) ∣ (a * x + β * y) ^ 2 :=
      (dvd_add_left (dvd_mul_of_dvd_left hpn _))
    have e2 : (p : ℤ) ∣ a * x + (β + n) * y ↔ (p : ℤ) ∣ a * x + β * y := by
      have : a * x + (β + n) * y = (a * x + β * y) + n * y := by ring
      rw [this]
      exact dvd_add_left (dvd_mul_of_dvd_left hpn _)
    rw [e1, e2]
    exact ⟨hprime.dvd_of_dvd_pow, fun h => dvd_pow h two_ne_zero⟩

/-- The number of units of ZMod g as a count of `IsUnit`. -/
theorem card_isUnit_zmod (g : ℕ) [NeZero g] :
    (Finset.univ.filter (fun u : ZMod g => IsUnit u)).card = Nat.totient g := by
  rw [← ZMod.card_units_eq_totient, ← Fintype.card_subtype]
  let e : (ZMod g)ˣ ≃ {u : ZMod g // IsUnit u} :=
    { toFun := fun x => ⟨x, x.isUnit⟩
      invFun := fun x => x.2.unit
      left_inv := fun x => by ext; simp
      right_inv := fun x => by ext; simp }
  exact Fintype.card_congr e.symm

/-- **Good residues of a linear form**: for a a unit mod g, #{(w₁, w₂) ∈ (ℤ/g)² : a w₁ + k w₂ is a unit} = g·φ(g). -/
theorem card_good_residues (g : ℕ) [NeZero g] (a k : ZMod g) (ha : IsUnit a) :
    (Finset.univ.filter (fun w : ZMod g × ZMod g => IsUnit (a * w.1 + k * w.2))).card = g * Nat.totient g := by
  classical
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  have hinner : ∀ w₂ : ZMod g, (∑ w₁ : ZMod g, if IsUnit (a * w₁ + k * w₂) then 1 else 0) = Nat.totient g := by
    intro w₂
    let e : ZMod g ≃ ZMod g := (Units.mulLeft ha.unit).trans (Equiv.addRight (k * w₂))
    rw [← card_isUnit_zmod g, Finset.card_filter]
    exact Fintype.sum_equiv e _ _ (fun w₁ => by simp [e, Units.mulLeft_apply])
  simp only [hinner, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]

theorem isUnit_intCast_iff_gcd (g : ℕ) (z : ℤ) : IsUnit (z : ZMod g) ↔ Int.gcd z g = 1 := by
  have hg : Int.gcd z g = Nat.gcd z.natAbs g := by simp [Int.gcd]
  rw [hg]
  rcases Int.natAbs_eq z with h | h
  · rw [h, Int.cast_natCast, ZMod.isUnit_iff_coprime, Int.natAbs_natCast]
  · rw [h, Int.cast_neg, Int.cast_natCast, IsUnit.neg_iff, ZMod.isUnit_iff_coprime, Int.natAbs_neg,
      Int.natAbs_natCast]

open Filter Topology LeanClassics.IdonealEllipse in
/-- **Coset count**: #{z ∈ ℤ² : Q(ρ + g z) ≤ N}/N → (2π/√(4ac − b²))/g². -/
theorem tendsto_card_coset {a b c : ℝ} (ha : 0 < a) (hD : 0 < 4 * a * c - b ^ 2) {g : ℕ} (hg : 0 < g)
    (ρ : ℤ × ℤ) :
    Tendsto (fun N : ℝ => (Nat.card {z : ℤ × ℤ |
        qf a b c (toR2 (ρ.1 + g * z.1, ρ.2 + g * z.2)) ≤ N} : ℝ) / N) atTop
      (𝓝 (2 * Real.pi / Real.sqrt (4 * a * c - b ^ 2) / (g : ℝ) ^ 2)) := by
  have hg2 : (0 : ℝ) < (g : ℝ) ^ 2 := by positivity
  set r : Fin 2 → ℝ := ![(ρ.1 : ℝ) / g, (ρ.2 : ℝ) / g]
  have hq : ∀ z : ℤ × ℤ, qf a b c (toR2 (ρ.1 + g * z.1, ρ.2 + g * z.2))
      = (g : ℝ) ^ 2 * qf a b c (toR2 z + r) := by
    intro z
    have hg0 : (g : ℝ) ≠ 0 := by positivity
    simp only [qf, toR2, r, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    field_simp
    ring
  have hset : ∀ N : ℝ, {z : ℤ × ℤ | qf a b c (toR2 (ρ.1 + g * z.1, ρ.2 + g * z.2)) ≤ N}
      = {z : ℤ × ℤ | qf a b c (toR2 z + r) ≤ N / (g : ℝ) ^ 2} := by
    intro N; ext z
    simp only [Set.mem_ofPred_eq]
    rw [hq, le_div_iff₀ hg2, mul_comm]
  have hB2 := (tendsto_card_qf_shift ha hD r).comp (tendsto_id.atTop_div_const hg2)
  have h := hB2.div_const ((g : ℝ) ^ 2)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [Function.comp_apply, id]
  rw [hset N, div_div, div_mul_cancel₀ _ hg2.ne']

/-- The lattice point ρ̂ + g z, with ρ̂ ∈ [0, g)² the canonical lift of ρ ∈ (ℤ/g)². -/
def shiftPt (g : ℕ) (ρ : ZMod g × ZMod g) (z : ℤ × ℤ) : ℤ × ℤ :=
  ((ρ.1.val : ℤ) + g * z.1, (ρ.2.val : ℤ) + g * z.2)

/-- Reduction of a lattice point mod g. -/
def redPt (g : ℕ) (v : ℤ × ℤ) : ZMod g × ZMod g := ((v.1 : ZMod g), (v.2 : ZMod g))

theorem redPt_shiftPt (g : ℕ) [NeZero g] (ρ : ZMod g × ZMod g) (z : ℤ × ℤ) : redPt g (shiftPt g ρ z) = ρ := by
  simp [redPt, shiftPt]

theorem shiftPt_injective (g : ℕ) [NeZero g] (ρ : ZMod g × ZMod g) : Function.Injective (shiftPt g ρ) := by
  intro z w h
  have hg : (g : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne g
  simp only [shiftPt, Prod.mk.injEq, add_right_inj, mul_right_inj' hg] at h
  exact Prod.ext h.1 h.2

theorem exists_shiftPt (g : ℕ) [NeZero g] (v : ℤ × ℤ) : ∃ z, shiftPt g (redPt g v) z = v := by
  have h1 : (g : ℤ) ∣ v.1 - ((v.1 : ZMod g).val : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp
  have h2 : (g : ℤ) ∣ v.2 - ((v.2 : ZMod g).val : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  refine ⟨(k1, k2), Prod.ext ?_ ?_⟩
  · show ((v.1 : ZMod g).val : ℤ) + g * k1 = v.1
    linarith
  · show ((v.2 : ZMod g).val : ℤ) + g * k2 = v.2
    linarith

/-- **Splitting by residues**: the points of S with a good residue are counted coset by coset. -/
theorem card_split_residues (g : ℕ) [NeZero g] (S : Set (ℤ × ℤ)) (hS : S.Finite)
    (good : ZMod g × ZMod g → Prop) [DecidablePred good] :
    Nat.card {v : ℤ × ℤ | v ∈ S ∧ good (redPt g v)}
      = ∑ ρ ∈ Finset.univ.filter good, Nat.card {z : ℤ × ℤ | shiftPt g ρ z ∈ S} := by
  classical
  have hT : {v : ℤ × ℤ | v ∈ S ∧ good (redPt g v)}.Finite := hS.subset fun v hv => hv.1
  rw [Nat.card_eq_card_finite_toFinset hT,
    Finset.card_eq_sum_card_fiberwise (f := redPt g) (t := Finset.univ.filter good)
      (fun v hv => by
        rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hv
        rw [Finset.mem_coe]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2⟩)]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hgood : good ρ := (Finset.mem_filter.mp hρ).2
  rw [← Nat.card_image_of_injective (shiftPt_injective g ρ), ← Set.ncard_coe_finset,
    ← Nat.card_coe_set_eq]
  congr 2
  ext v
  simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨⟨hvS, -⟩, hvρ⟩
    obtain ⟨z, hz⟩ := exists_shiftPt g v
    rw [hvρ] at hz
    exact ⟨z, by rw [hz]; exact hvS, hz⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨hz, by rw [redPt_shiftPt]; exact hgood⟩, redPt_shiftPt g ρ z⟩

/-- Q(v) = a v₁² + b v₁ v₂ + c v₂² for an integer form. -/
def fv (a b c : ℤ) (v : ℤ × ℤ) : ℤ := a * v.1 ^ 2 + b * v.1 * v.2 + c * v.2 ^ 2

open Filter Topology LeanClassics.IdonealEllipse in
theorem fv_cast (a b c : ℤ) (v : ℤ × ℤ) : (fv a b c v : ℝ) = qf (a : ℝ) b c (toR2 v) := by
  simp [fv, qf, toR2]

open Filter Topology LeanClassics.IdonealEllipse in
/-- **Per-form count, good case**: for (a, 2β, c) with β² − ac = −n, a > 0 and gcd(a, 4n) = 1,
#{v : Q(v) ≤ N, gcd(Q(v), 4n) = 1}/N → (φ(4n)/4n)·2π/√(4ac − (2β)²). -/
theorem tendsto_coprime_count_good {a β c : ℤ} {n : ℕ} [NeZero n] (hdisc : β ^ 2 - a * c = -(n : ℤ))
    (ha : Int.gcd a (4 * n : ℕ) = 1) (hapos : 0 < a) :
    Tendsto (fun N : ℝ => (Nat.card {v : ℤ × ℤ | (fv a (2 * β) c v : ℝ) ≤ N ∧
        Int.gcd (fv a (2 * β) c v) (4 * n : ℕ) = 1} : ℝ) / N) atTop
      (𝓝 ((Nat.totient (4 * n) : ℝ) / (4 * n : ℕ) *
        (2 * Real.pi / Real.sqrt (4 * (a : ℝ) * c - ((2 * β : ℤ) : ℝ) ^ 2)))) := by
  classical
  set g : ℕ := 4 * n with hgdef
  have : NeZero g := ⟨by have := NeZero.ne n; omega⟩
  have hg : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have haR : (0 : ℝ) < a := by exact_mod_cast hapos
  have hDR : (0 : ℝ) < 4 * (a : ℝ) * c - ((2 * β : ℤ) : ℝ) ^ 2 := by
    have : (4 * a * c - (2 * β) ^ 2 : ℤ) = 4 * n := by linear_combination (-4) * hdisc
    have hn : (0 : ℤ) < 4 * n := by have := NeZero.ne n; positivity
    exact_mod_cast (show (0 : ℤ) < 4 * a * c - (2 * β) ^ 2 by rw [this]; exact hn)
  set A := 2 * Real.pi / Real.sqrt (4 * (a : ℝ) * c - ((2 * β : ℤ) : ℝ) ^ 2)
  set good : ZMod g × ZMod g → Prop :=
    fun ρ => IsUnit ((a : ZMod g) * ρ.1 + ((β + n : ℤ) : ZMod g) * ρ.2)
  have hgoodv : ∀ v : ℤ × ℤ, Int.gcd (fv a (2 * β) c v) g = 1 ↔ good (redPt g v) := by
    intro v
    have h := gcd_form_iff_gcd_linear hdisc ha v.1 v.2
    simp only [fv, good, redPt]
    rw [h, ← isUnit_intCast_iff_gcd]
    push_cast
    ring_nf
  have hset : ∀ N : ℝ, {v : ℤ × ℤ | (fv a (2 * β) c v : ℝ) ≤ N ∧ Int.gcd (fv a (2 * β) c v) g = 1}
      = {v | v ∈ {w : ℤ × ℤ | (fv a (2 * β) c w : ℝ) ≤ N} ∧ good (redPt g v)} := by
    intro N; ext v; simp only [Set.mem_ofPred_eq, hgoodv]
  have hfinS : ∀ N : ℝ, {w : ℤ × ℤ | (fv a (2 * β) c w : ℝ) ≤ N}.Finite := by
    intro N
    have := finite_qf_le haR hDR N
    simpa only [fv_cast] using this
  have hsplit : ∀ N : ℝ, (Nat.card {v : ℤ × ℤ | (fv a (2 * β) c v : ℝ) ≤ N ∧
      Int.gcd (fv a (2 * β) c v) g = 1} : ℝ) / N
      = ∑ ρ ∈ Finset.univ.filter good, (Nat.card {z : ℤ × ℤ |
          qf (a : ℝ) ((2 * β : ℤ) : ℝ) c (toR2 (((ρ.1.val : ℕ) : ℤ) + g * z.1, ((ρ.2.val : ℕ) : ℤ) + g * z.2))
            ≤ N} : ℝ) / N := by
    intro N
    rw [hset N, card_split_residues g _ (hfinS N), Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have e : {z : ℤ × ℤ | shiftPt g ρ z ∈ {w : ℤ × ℤ | (fv a (2 * β) c w : ℝ) ≤ N}}
        = {z : ℤ × ℤ | qf (a : ℝ) ((2 * β : ℤ) : ℝ) c
            (toR2 (((ρ.1.val : ℕ) : ℤ) + g * z.1, ((ρ.2.val : ℕ) : ℤ) + g * z.2)) ≤ N} := by
      ext z; simp only [Set.mem_ofPred_eq, shiftPt, fv_cast]
    rw [e]
  have hlim : Tendsto (fun N : ℝ => ∑ ρ ∈ Finset.univ.filter good, (Nat.card {z : ℤ × ℤ |
          qf (a : ℝ) ((2 * β : ℤ) : ℝ) c (toR2 (((ρ.1.val : ℕ) : ℤ) + g * z.1, ((ρ.2.val : ℕ) : ℤ) + g * z.2))
            ≤ N} : ℝ) / N) atTop (𝓝 (∑ ρ ∈ Finset.univ.filter good, A / (g : ℝ) ^ 2)) :=
    tendsto_finsetSum _ fun ρ _ =>
      tendsto_card_coset haR hDR hg (((ρ.1.val : ℕ) : ℤ), ((ρ.2.val : ℕ) : ℤ))
  have hcard : (Finset.univ.filter good).card = g * Nat.totient g := by
    have hu : IsUnit (a : ZMod g) := (isUnit_intCast_iff_gcd g a).mpr ha
    exact card_good_residues g _ _ hu
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hlim
  have hval : ((g * Nat.totient g : ℕ) : ℝ) * (A / (g : ℝ) ^ 2) = (Nat.totient g : ℝ) / (g : ℕ) * A := by
    have : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
    push_cast
    field_simp
  rw [hval] at hlim
  exact hlim.congr fun N => (hsplit N).symm

theorem card_image_eq_of_bij {P : ℤ × ℤ → Prop} {Q : ℤ × ℤ → Prop} (γ δ : ℤ × ℤ → ℤ × ℤ)
    (hγδ : ∀ u, γ (δ u) = u) (hδγ : ∀ u, δ (γ u) = u) (hPQ : ∀ u, P (γ u) ↔ Q u) :
    Nat.card {v | P v} = Nat.card {u | Q u} := by
  have hinj : Function.Injective γ := fun u w h => by rw [← hδγ u, ← hδγ w, h]
  rw [← Nat.card_image_of_injective hinj {u | Q u}]
  congr 2
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro hv; exact ⟨δ v, (hPQ (δ v)).mp (by rw [hγδ]; exact hv), hγδ v⟩
  · rintro ⟨u, hu, rfl⟩; exact (hPQ u).mpr hu

open Filter Topology LeanClassics.IdonealEllipse in
/-- **Per-form count**: for a primitive positive definite form (a, b, c) of discriminant −4n,
#{v : Q(v) ≤ N, gcd(Q(v), 4n) = 1}/N → (φ(4n)/4n)·2π/√(4n). Change variables by γ ∈ SL₂(ℤ) whose first column is
a primitive vector with Q coprime to 4n (Cox 2.25), then use the good case. -/
theorem tendsto_coprime_count {a b c : ℤ} {n : ℕ} [NeZero n] (hdisc : b ^ 2 - 4 * a * c = -4 * (n : ℤ))
    (hprim : Int.gcd (Int.gcd a b) c = 1) (hapos : 0 < a) :
    Tendsto (fun N : ℝ => (Nat.card {v : ℤ × ℤ | (fv a b c v : ℝ) ≤ N ∧
        Int.gcd (fv a b c v) (4 * n : ℕ) = 1} : ℝ) / N) atTop
      (𝓝 ((Nat.totient (4 * n) : ℝ) / (4 * n : ℕ) * (2 * Real.pi / Real.sqrt ((4 * n : ℕ) : ℝ)))) := by
  have hn0 : n ≠ 0 := NeZero.ne n
  obtain ⟨x, y, hxy, hQ⟩ := exists_coprime_value a b c hprim (4 * n) (by omega)
  have hbez := Int.gcd_eq_gcd_ab x y
  rw [hxy, Nat.cast_one] at hbez
  obtain ⟨w, z, hdet⟩ : ∃ w z : ℤ, x * w - y * z = 1 := ⟨Int.gcdA x y, -Int.gcdB x y, by linarith⟩
  set a' := fv a b c (x, y) with ha'
  set b' := 2 * a * x * z + b * (x * w + y * z) + 2 * c * y * w with hb'
  set c' := fv a b c (z, w) with hc'
  have hdisc' : b' ^ 2 - 4 * a' * c' = -4 * (n : ℤ) := by
    simp only [ha', hb', hc', fv]
    linear_combination (x * w - y * z) ^ 2 * hdisc + (-4 * (n : ℤ)) * (x * w - y * z + 1) * hdet
  -- b' is even
  have h2b : (2 : ℤ) ∣ b' := by
    have : (2 : ℤ) ∣ b' ^ 2 := ⟨2 * (a' * c' - n), by linear_combination hdisc'⟩
    exact Int.prime_two.dvd_of_dvd_pow this
  obtain ⟨β, hβ⟩ := h2b
  have hdiscβ : β ^ 2 - a' * c' = -(n : ℤ) := by
    have h4 : 4 * (β ^ 2 - a' * c' + n) = 0 := by rw [hβ] at hdisc'; linear_combination hdisc'
    have := (mul_eq_zero.mp h4).resolve_left (by norm_num)
    linarith
  -- a' > 0
  have ha'nn : 0 ≤ a' := by
    have h4 : 4 * a * a' = (2 * a * x + b * y) ^ 2 + 4 * n * y ^ 2 := by
      simp only [ha', fv]; linear_combination (-(y ^ 2)) * hdisc
    nlinarith [sq_nonneg (2 * a * x + b * y), sq_nonneg y]
  have ha'0 : a' ≠ 0 := by
    intro h0
    have hQ' : Int.gcd a' (4 * n : ℕ) = 1 := hQ
    rw [h0, Int.gcd_zero_left] at hQ'
    simp only [Int.natAbs_natCast] at hQ'
    omega
  have ha'pos : 0 < a' := lt_of_le_of_ne ha'nn (Ne.symm ha'0)
  have hgood := tendsto_coprime_count_good hdiscβ (by rw [ha']; exact hQ) ha'pos
  have hD : 4 * (a' : ℝ) * c' - ((2 * β : ℤ) : ℝ) ^ 2 = ((4 * n : ℕ) : ℝ) := by
    have : (4 * a' * c' - (2 * β) ^ 2 : ℤ) = 4 * n := by linear_combination (-4) * hdiscβ
    exact_mod_cast this
  rw [hD] at hgood
  refine hgood.congr fun N => ?_
  congr 2
  refine (card_image_eq_of_bij (fun u => (x * u.1 + z * u.2, y * u.1 + w * u.2))
    (fun u => (w * u.1 - z * u.2, -y * u.1 + x * u.2)) ?_ ?_ ?_).symm
  · intro u
    refine Prod.ext ?_ ?_
    · show x * (w * u.1 - z * u.2) + z * (-y * u.1 + x * u.2) = u.1
      linear_combination u.1 * hdet
    · show y * (w * u.1 - z * u.2) + w * (-y * u.1 + x * u.2) = u.2
      linear_combination u.2 * hdet
  · intro u
    refine Prod.ext ?_ ?_
    · show w * (x * u.1 + z * u.2) - z * (y * u.1 + w * u.2) = u.1
      linear_combination u.1 * hdet
    · show -y * (x * u.1 + z * u.2) + x * (y * u.1 + w * u.2) = u.2
      linear_combination u.2 * hdet
  · intro u
    have hev : fv a b c (x * u.1 + z * u.2, y * u.1 + w * u.2) = fv a' (2 * β) c' u := by
      rw [← hβ]; simp only [ha', hb', hc', fv]; ring
    rw [hev]

/-! ### Assembly: `GeometricCount` -/

section assembly

open LeanClassics.IdonealList LeanClassics.IdonealDirichlet

theorem red_bounds {n : ℕ} {a b c : ℤ} (hn : 1 ≤ n) (hr : IsReducedForm n a b c) :
    0 < a ∧ a ≤ 4 * n ∧ -(4 * n : ℤ) ≤ b ∧ b ≤ 4 * n ∧ 0 ≤ c ∧ c ≤ 8 * n := by
  have ha := LeanClassics.IdonealGenus.red_pos hn hr
  obtain ⟨hd, hba, hac, -, -⟩ := hr
  have hb := abs_le.mp hba
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith [abs_nonneg b, sq_abs b]
  have h3 : 3 * a ^ 2 ≤ 4 * n := by nlinarith
  have ha4 : a ≤ 4 * n := by nlinarith
  refine ⟨ha, ha4, by linarith, by linarith, by linarith, ?_⟩
  nlinarith

theorem finite_reduced {n : ℕ} (hn : 1 ≤ n) :
    {t : ℤ × ℤ × ℤ | IsReducedForm n t.1 t.2.1 t.2.2}.Finite := by
  refine (Set.finite_Icc ((0 : ℤ), (-(4 * n : ℤ), (0 : ℤ))) ((4 * n : ℤ), ((4 * n : ℤ), (8 * n : ℤ)))).subset
    fun t ht => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := red_bounds hn ht
  exact ⟨⟨h1.le, h3, h5⟩, ⟨h2, h4, h6⟩⟩

/-- The finite set of reduced forms. -/
def redSet (n : ℕ) (hn : 1 ≤ n) : Finset (ℤ × ℤ × ℤ) := (finite_reduced hn).toFinset

theorem mem_redSet {n : ℕ} (hn : 1 ≤ n) (t : ℤ × ℤ × ℤ) :
    t ∈ redSet n hn ↔ IsReducedForm n t.1 t.2.1 t.2.2 := by
  simp [redSet]

theorem formClassNumber_eq_card {n : ℕ} (hn : 1 ≤ n) : formClassNumber n = (redSet n hn).card := by
  rw [formClassNumber, Set.ncard_eq_toFinset_card _ (finite_reduced hn)]
  rfl

open LeanClassics.IdonealEllipse in
theorem finite_fv_le {n : ℕ} (hn : 1 ≤ n) {t : ℤ × ℤ × ℤ} (ht : IsReducedForm n t.1 t.2.1 t.2.2) (Y : ℝ) :
    {v : ℤ × ℤ | (fv t.1 t.2.1 t.2.2 v : ℝ) ≤ Y}.Finite := by
  have ha := LeanClassics.IdonealGenus.red_pos hn ht
  have hD : (0 : ℝ) < 4 * (t.1 : ℝ) * t.2.2 - (t.2.1 : ℝ) ^ 2 := by
    have h1 : (4 * t.1 * t.2.2 - t.2.1 ^ 2 : ℤ) = 4 * n := by linarith [ht.1]
    have h2 : (0 : ℤ) < 4 * n := by omega
    exact_mod_cast (show (0 : ℤ) < 4 * t.1 * t.2.2 - t.2.1 ^ 2 by rw [h1]; exact h2)
  have := finite_qf_le (by exact_mod_cast ha : (0 : ℝ) < t.1) hD Y
  simpa only [fv_cast] using this

theorem finite_fv_eq {n : ℕ} (hn : 1 ≤ n) {t : ℤ × ℤ × ℤ} (ht : IsReducedForm n t.1 t.2.1 t.2.2) (m : ℕ) :
    {v : ℤ × ℤ | fv t.1 t.2.1 t.2.2 v = m}.Finite :=
  (finite_fv_le hn ht m).subset fun v hv => by
    simp only [Set.mem_ofPred_eq] at hv ⊢; exact_mod_cast hv.le

theorem formEval_eq_fv (t : ℤ × ℤ × ℤ) (v : ℤ × ℤ) : formEval t v = fv t.1 t.2.1 t.2.2 v := rfl

/-- repCount n m = Σ over reduced forms t of #{v : Q_t(v) = m}. -/
theorem repCount_eq_sum {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    repCount n m = ∑ t ∈ redSet n hn, Nat.card {v : ℤ × ℤ | fv t.1 t.2.1 t.2.2 v = m} := by
  classical
  have hfin : ∀ t : redSet n hn, Finite {v : ℤ × ℤ | fv t.1.1 t.1.2.1 t.1.2.2 v = m} := fun t =>
    (finite_fv_eq hn ((mem_redSet hn t.1).mp t.2) m).to_subtype
  let e : {p : (ℤ × ℤ × ℤ) × (ℤ × ℤ) | IsReducedForm n p.1.1 p.1.2.1 p.1.2.2 ∧ formEval p.1 p.2 = m} ≃
      Σ t : redSet n hn, {v : ℤ × ℤ | fv t.1.1 t.1.2.1 t.1.2.2 v = m} :=
    { toFun := fun p => ⟨⟨p.1.1, (mem_redSet hn _).mpr p.2.1⟩, ⟨p.1.2, p.2.2⟩⟩
      invFun := fun q => ⟨(q.1.1, q.2.1), (mem_redSet hn _).mp q.1.2, q.2.2⟩
      left_inv := fun p => rfl
      right_inv := fun q => rfl }
  rw [repCount, ← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma]
  exact Finset.sum_coe_sort (redSet n hn) (fun t => Nat.card {v : ℤ × ℤ | fv t.1 t.2.1 t.2.2 v = m})

theorem fv_nonneg_of_red {n : ℕ} (hn : 1 ≤ n) {t : ℤ × ℤ × ℤ} (ht : IsReducedForm n t.1 t.2.1 t.2.2)
    (v : ℤ × ℤ) : 0 ≤ fv t.1 t.2.1 t.2.2 v := by
  have ha := LeanClassics.IdonealGenus.red_pos hn ht
  have h4 : 4 * t.1 * fv t.1 t.2.1 t.2.2 v = (2 * t.1 * v.1 + t.2.1 * v.2) ^ 2 + 4 * n * v.2 ^ 2 := by
    simp only [fv]; linear_combination (-(v.2 ^ 2)) * ht.1
  have hn0 : (0 : ℤ) ≤ n := by positivity
  nlinarith [sq_nonneg (2 * t.1 * v.1 + t.2.1 * v.2), sq_nonneg v.2, mul_nonneg hn0 (sq_nonneg v.2)]

/-- Regrouping: Σ_{m ≤ N} coprimeRep n m = Σ over reduced t of #{v : Q_t(v) ≤ N, gcd(Q_t(v), 4n) = 1}. -/
theorem sum_coprimeRep_eq {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, coprimeRep n m
      = ∑ t ∈ redSet n hn, (Nat.card {v : ℤ × ℤ | (fv t.1 t.2.1 t.2.2 v : ℝ) ≤ N ∧
          Int.gcd (fv t.1 t.2.1 t.2.2 v) (4 * n : ℕ) = 1} : ℝ) := by
  classical
  have hm : ∀ m, coprimeRep n m = ∑ t ∈ redSet n hn,
      (if Nat.Coprime m (4 * n) then (Nat.card {v : ℤ × ℤ | fv t.1 t.2.1 t.2.2 v = m} : ℝ) else 0) := by
    intro m
    unfold coprimeRep
    split_ifs with hc
    · rw [repCount_eq_sum hn m, Nat.cast_sum]
    · simp
  rw [Finset.sum_congr rfl fun m _ => hm m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htr := (mem_redSet hn t).mp ht
  set S := {v : ℤ × ℤ | (fv t.1 t.2.1 t.2.2 v : ℝ) ≤ N ∧ Int.gcd (fv t.1 t.2.1 t.2.2 v) (4 * n : ℕ) = 1}
  have hS : S.Finite := (finite_fv_le hn htr N).subset fun v hv => hv.1
  have h4n : 4 * n ≠ 1 := by omega
  have hmem : ∀ v ∈ hS.toFinset, (fv t.1 t.2.1 t.2.2 v).toNat ∈
      (Finset.Icc 1 N).filter (fun m => Nat.Coprime m (4 * n)) := by
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv
    obtain ⟨hle, hg⟩ := hv
    have h0 := fv_nonneg_of_red hn htr v
    have hne : fv t.1 t.2.1 t.2.2 v ≠ 0 := by
      intro h; rw [h, Int.gcd_zero_left, Int.natAbs_natCast] at hg; exact h4n hg
    have hcop : Nat.Coprime (fv t.1 t.2.1 t.2.2 v).toNat (4 * n) := by
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h0
      rw [hk, Int.gcd_natCast_natCast] at hg
      rw [hk, Int.toNat_natCast]
      exact hg
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hcop⟩
    have : (fv t.1 t.2.1 t.2.2 v : ℝ) ≤ (N : ℤ) := by exact_mod_cast hle
    have : fv t.1 t.2.1 t.2.2 v ≤ N := by exact_mod_cast this
    omega
  rw [Nat.card_eq_card_finite_toFinset hS, Finset.card_eq_sum_card_fiberwise hmem, Nat.cast_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hmI => ?_
  split_ifs with hc
  · congr 1
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    congr 2
    ext v
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S]
    have hm1 := (Finset.mem_Icc.mp hmI)
    constructor
    · intro hv
      refine ⟨⟨?_, ?_⟩, by rw [hv]; simp⟩
      · rw [hv]; exact_mod_cast hm1.2
      · rw [hv, Int.gcd_natCast_natCast]; exact hc
    · rintro ⟨⟨-, -⟩, hv⟩
      have h0 := fv_nonneg_of_red hn htr v
      omega
  · rfl

theorem eulerP_eq_totient {n : ℕ} (hn : n ≠ 0) : eulerP n = (Nat.totient (4 * n) : ℝ) / (4 * n : ℕ) := by
  have h := Nat.totient_eq_mul_prod_factors (4 * n)
  have h' : (Nat.totient (4 * n) : ℝ) = (4 * n : ℕ) * ∏ p ∈ (4 * n).primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) h
    push_cast at this ⊢
    exact this
  have h4 : ((4 * n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 4 * n ≠ 0 by omega)
  rw [h', mul_div_cancel_left₀ _ h4, eulerP]

open Filter Topology in
/-- **(B), proved: `GeometricCount n`** for every n ≥ 1. -/
theorem geometricCount (n : ℕ) [NeZero n] : GeometricCount n := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  unfold GeometricCount
  set K := (Nat.totient (4 * n) : ℝ) / (4 * n : ℕ) * (2 * Real.pi / Real.sqrt ((4 * n : ℕ) : ℝ))
  have hper : ∀ t ∈ redSet n hn, Tendsto (fun N : ℕ => (Nat.card {v : ℤ × ℤ |
      (fv t.1 t.2.1 t.2.2 v : ℝ) ≤ N ∧ Int.gcd (fv t.1 t.2.1 t.2.2 v) (4 * n : ℕ) = 1} : ℝ) / N)
      atTop (𝓝 K) := by
    intro t ht
    have htr := (mem_redSet hn t).mp ht
    have h := tendsto_coprime_count (n := n) (by linarith [htr.1] : t.2.1 ^ 2 - 4 * t.1 * t.2.2 = -4 * (n : ℤ))
      htr.2.2.2.2 (LeanClassics.IdonealGenus.red_pos hn htr)
    exact h.comp tendsto_natCast_atTop_atTop
  have hsum := tendsto_finsetSum (redSet n hn) hper
  rw [Finset.sum_const, nsmul_eq_mul, ← formClassNumber_eq_card hn] at hsum
  have hK : (formClassNumber n : ℝ) * K = (formClassNumber n : ℝ) * Real.pi / Real.sqrt n * eulerP n := by
    rw [eulerP_eq_totient (NeZero.ne n)]
    have hs : Real.sqrt ((4 * n : ℕ) : ℝ) = 2 * Real.sqrt n := by
      rw [show ((4 * n : ℕ) : ℝ) = 2 ^ 2 * n by push_cast; ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    simp only [K, hs]
    field_simp
  rw [hK] at hsum
  refine hsum.congr fun N => ?_
  rw [← Finset.sum_div, sum_coprimeRep_eq hn N]

/-- **The lower bound from (A) alone**: (B) is proved, so `RepLower` for n ≥ 2 gives `DirichletLowerForms`. -/
theorem dirichletLower_of_repLower (hA : ∀ (n : ℕ) [NeZero n], 2 ≤ n → RepLower n) : DirichletLowerForms :=
  dirichletLower_of hA (fun n _ _ => geometricCount n)

/-- **Every idoneal n is one of Euler's 65**, with the class number input reduced to (A) `RepLower`. -/
theorem idoneal_mem_list65_of_repLower (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths)
    (hA : ∀ (n : ℕ) [NeZero n], 2 ≤ n → RepLower n) (hN : IdonealNumericCover) (hS : IdonealSearchCertificate)
    {n : ℕ} (hn : IsIdoneal n) : n ∈ LeanClassics.IdonealConsts.idonealList65 :=
  idoneal_mem_list65_of_lower H (dirichletLower_of_repLower hA) hN hS hn

end assembly

end LeanClassics.IdonealGeom
