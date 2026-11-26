/-
**(A) `RepLower`, proved, and the class number lower bound with no named Prop** (idoneal full chain, session F8).

* SL₂(ℤ) action on forms (`act`, `act_mul`, `disc_act`, `prim_act`). `exists_reduce`: every primitive positive
  definite form of disc −4n is equivalent to a reduced one (Cox Thm 2.8, existence only).
* Roots β of β² ≡ −n (mod m′) give the primitive forms (m′, 2β, (β² + n)/m′) (`rootForm_disc`, `rootForm_prim`).
  Reducing gives primitive representations of m′. `polar_congr` recovers β mod m′ from the middle coefficient, so
  `repCount_ge`: repCount n m ≥ 2·Σ_{g² ∣ m} #roots(m/g²), via the injection (g, β, ±) ↦ (t, ±g·γ⁻¹e₁).
* `Gsum_le_Fsum`: Σ_{d ∣ m} Re χ(d) ≤ Σ_{g² ∣ m} #roots(m/g²) for m coprime to 4n. By induction over prime
  powers and coprime products: Hensel lift (`hensel_lift`, two roots mod p^k when χ(p) = 1), CRT
  (`card_rootsF_mul`, `Fsum_mul`), multiplicativity of Σχ (`Gsum_mul`).
* `repLower n : RepLower n`, `dirichletLowerForms : DirichletLowerForms`.
* Headlines `idoneal_lt_d0_proved`, `idoneal_mem_list65_proved`.
-/
import LeanClassics.IdonealGeom

noncomputable section

namespace LeanClassics.IdonealRep

open LeanClassics.IdonealList LeanClassics.IdonealGeom

/-- Q_f(v) for a form f = (a, b, c). -/
def ev (f : ℤ × ℤ × ℤ) (v : ℤ × ℤ) : ℤ := fv f.1 f.2.1 f.2.2 v

/-- The polar form B_f(v, w) = Q_f(v + w) − Q_f(v) − Q_f(w). -/
def polar (f : ℤ × ℤ × ℤ) (v w : ℤ × ℤ) : ℤ :=
  2 * f.1 * v.1 * w.1 + f.2.1 * (v.1 * w.2 + v.2 * w.1) + 2 * f.2.2 * v.2 * w.2

/-- γ = (p, q, r, s) is the matrix [[p, q], [r, s]]. -/
def app (γ : ℤ × ℤ × ℤ × ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (γ.1 * v.1 + γ.2.1 * v.2, γ.2.2.1 * v.1 + γ.2.2.2 * v.2)

def det (γ : ℤ × ℤ × ℤ × ℤ) : ℤ := γ.1 * γ.2.2.2 - γ.2.1 * γ.2.2.1

def mulM (γ δ : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (γ.1 * δ.1 + γ.2.1 * δ.2.2.1, γ.1 * δ.2.1 + γ.2.1 * δ.2.2.2,
    γ.2.2.1 * δ.1 + γ.2.2.2 * δ.2.2.1, γ.2.2.1 * δ.2.1 + γ.2.2.2 * δ.2.2.2)

/-- f ∘ γ: the form v ↦ Q_f(γ v). -/
def act (f : ℤ × ℤ × ℤ) (γ : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (ev f (γ.1, γ.2.2.1), polar f (γ.1, γ.2.2.1) (γ.2.1, γ.2.2.2), ev f (γ.2.1, γ.2.2.2))

def disc (f : ℤ × ℤ × ℤ) : ℤ := f.2.1 ^ 2 - 4 * f.1 * f.2.2

theorem ev_act (f : ℤ × ℤ × ℤ) (γ : ℤ × ℤ × ℤ × ℤ) (v : ℤ × ℤ) : ev (act f γ) v = ev f (app γ v) := by
  simp only [ev, act, polar, app, fv]; ring

theorem polar_act (f : ℤ × ℤ × ℤ) (γ : ℤ × ℤ × ℤ × ℤ) (v w : ℤ × ℤ) :
    polar (act f γ) v w = polar f (app γ v) (app γ w) := by
  simp only [ev, act, polar, app, fv]; ring

theorem act_mul (f : ℤ × ℤ × ℤ) (γ δ : ℤ × ℤ × ℤ × ℤ) : act (act f γ) δ = act f (mulM γ δ) := by
  simp only [ev, act, polar, mulM, fv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

theorem det_mul (γ δ : ℤ × ℤ × ℤ × ℤ) : det (mulM γ δ) = det γ * det δ := by
  simp only [det, mulM]; ring

theorem disc_act (f : ℤ × ℤ × ℤ) (γ : ℤ × ℤ × ℤ × ℤ) : disc (act f γ) = det γ ^ 2 * disc f := by
  simp only [disc, act, ev, polar, det, fv]; ring

/-- The inverse of a determinant-one matrix. -/
def inv (γ : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ := (γ.2.2.2, -γ.2.1, -γ.2.2.1, γ.1)

theorem act_act_inv (f : ℤ × ℤ × ℤ) (γ : ℤ × ℤ × ℤ × ℤ) (h : det γ = 1) : act (act f γ) (inv γ) = f := by
  rw [act_mul]
  have hm : mulM γ (inv γ) = (1, 0, 0, 1) := by
    simp only [mulM, inv, det] at h ⊢
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;> first | linear_combination h | ring
  rw [hm]
  simp only [act, ev, polar, fv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

/-- A prime dividing all coefficients of f ∘ γ divides all coefficients of f, when det γ = 1. -/
theorem prim_act {f : ℤ × ℤ × ℤ} (hprim : Int.gcd (Int.gcd f.1 f.2.1) f.2.2 = 1) (γ : ℤ × ℤ × ℤ × ℤ)
    (h : det γ = 1) : Int.gcd (Int.gcd (act f γ).1 (act f γ).2.1) (act f γ).2.2 = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hdg : (p : ℤ) ∣ (Int.gcd (Int.gcd (act f γ).1 (act f γ).2.1) (act f γ).2.2 : ℤ) :=
    Int.natCast_dvd_natCast.mpr hpd
  have h3 : (p : ℤ) ∣ (act f γ).2.2 := hdg.trans (Int.gcd_dvd_right _ _)
  have h12 : (p : ℤ) ∣ (Int.gcd (act f γ).1 (act f γ).2.1 : ℤ) := hdg.trans (Int.gcd_dvd_left _ _)
  have h1 : (p : ℤ) ∣ (act f γ).1 := h12.trans (Int.gcd_dvd_left _ _)
  have h2 : (p : ℤ) ∣ (act f γ).2.1 := h12.trans (Int.gcd_dvd_right _ _)
  set g := act f γ
  have hf := act_act_inv f γ h
  have hev : ∀ v, (p : ℤ) ∣ ev g v := fun v => by
    simp only [ev, fv]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left h1 _) ((dvd_mul_of_dvd_left h2 _).mul_right _))
      (dvd_mul_of_dvd_left h3 _)
  have hpol : ∀ v w, (p : ℤ) ∣ polar g v w := fun v w => by
    simp only [polar]
    exact dvd_add (dvd_add (((dvd_mul_of_dvd_right h1 2).mul_right _).mul_right _) (dvd_mul_of_dvd_left h2 _))
      (((dvd_mul_of_dvd_right h3 2).mul_right _).mul_right _)
  have hf1 : (p : ℤ) ∣ f.1 := by rw [← hf]; exact hev _
  have hf2 : (p : ℤ) ∣ f.2.1 := by rw [← hf]; exact hpol _ _
  have hf3 : (p : ℤ) ∣ f.2.2 := by rw [← hf]; exact hev _
  exact not_dvd_all_of_primitive hprim hp hf1 hf2 hf3

def prim (f : ℤ × ℤ × ℤ) : Prop := Int.gcd (Int.gcd f.1 f.2.1) f.2.2 = 1

def Tm (k : ℤ) : ℤ × ℤ × ℤ × ℤ := (1, k, 0, 1)
def Sm : ℤ × ℤ × ℤ × ℤ := (0, -1, 1, 0)

theorem act_Tm (f : ℤ × ℤ × ℤ) (k : ℤ) :
    act f (Tm k) = (f.1, f.2.1 + 2 * f.1 * k, f.1 * k ^ 2 + f.2.1 * k + f.2.2) := by
  simp only [act, Tm, ev, polar, fv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

theorem act_Sm (f : ℤ × ℤ × ℤ) : act f Sm = (f.2.2, -f.2.1, f.1) := by
  simp only [act, Sm, ev, polar, fv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

theorem det_Tm (k : ℤ) : det (Tm k) = 1 := by simp [det, Tm]
theorem det_Sm : det Sm = 1 := by simp [det, Sm]

/-- **Reduction exists**: every primitive positive definite form of discriminant −4n is properly equivalent to a
reduced one (Cox, Theorem 2.8, existence part). Strong induction on the first coefficient: translate b into
(−a, a], swap when c < a, and fix the boundary. -/
theorem exists_reduce {n : ℕ} (hn : 1 ≤ n) : ∀ (k : ℕ) (f : ℤ × ℤ × ℤ), f.1.toNat = k → 0 < f.1 →
    disc f = -4 * (n : ℤ) → prim f →
    ∃ γ, det γ = 1 ∧ IsReducedForm n (act f γ).1 (act f γ).2.1 (act f γ).2.2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro f hk hA hdisc hprim
  obtain ⟨A, B, C⟩ := f
  simp only at hk hA
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  -- translate
  set q := (A - B) / (2 * A) with hq
  have h2A : 0 < 2 * A := by linarith
  have hdm := Int.mul_ediv_add_emod (A - B) (2 * A)
  have hr0 := Int.emod_nonneg (A - B) h2A.ne'
  have hr1 := Int.emod_lt_of_pos (A - B) h2A
  set B1 := B + 2 * A * q with hB1
  have hB1lo : -A < B1 := by rw [hB1]; linarith
  have hB1hi : B1 ≤ A := by rw [hB1]; linarith
  set C1 := A * q ^ 2 + B * q + C with hC1
  have hf1 : act (A, B, C) (Tm q) = (A, B1, C1) := by rw [act_Tm]
  have hdisc1 : B1 ^ 2 - 4 * A * C1 = -4 * (n : ℤ) := by
    have := disc_act (A, B, C) (Tm q); rw [hf1, det_Tm] at this; simp only [disc] at this hdisc
    linarith
  have hprim1 : prim (A, B1, C1) := by
    have := prim_act hprim (Tm q) (det_Tm q); rw [hf1] at this; exact this
  have hC1pos : 0 < C1 := by nlinarith [sq_nonneg B1]
  have hB1abs : |B1| ≤ A := abs_le.mpr ⟨by linarith, hB1hi⟩
  rcases lt_trichotomy A C1 with hlt | heq | hgt
  · refine ⟨Tm q, det_Tm q, ?_⟩
    rw [hf1]
    refine ⟨hdisc1, hB1abs, hlt.le, fun h => ?_, hprim1⟩
    rcases h with h | h
    · rcases abs_eq (by linarith : (0 : ℤ) ≤ A) |>.mp h with h' | h'
      · linarith
      · linarith
    · exact absurd h hlt.ne
  · by_cases hB1nn : 0 ≤ B1
    · refine ⟨Tm q, det_Tm q, ?_⟩
      rw [hf1]
      exact ⟨hdisc1, hB1abs, heq.le, fun _ => hB1nn, hprim1⟩
    · refine ⟨mulM (Tm q) Sm, by rw [det_mul, det_Tm, det_Sm]; rfl, ?_⟩
      rw [← act_mul, hf1, act_Sm]
      simp only
      refine ⟨by linarith, by rw [abs_neg]; linarith, by linarith, fun _ => by linarith, ?_⟩
      have := prim_act hprim1 Sm det_Sm
      rw [act_Sm] at this
      exact this
  · -- swap and recurse
    have hlt : C1.toNat < k := by rw [← hk]; omega
    have hprim2 : prim (C1, -B1, A) := by
      have := prim_act hprim1 Sm det_Sm; rw [act_Sm] at this; exact this
    obtain ⟨γ2, hdet2, hred⟩ := IH C1.toNat hlt (C1, -B1, A) rfl hC1pos
      (by simp only [disc]; linarith) hprim2
    refine ⟨mulM (mulM (Tm q) Sm) γ2, by rw [det_mul, det_mul, det_Tm, det_Sm, hdet2]; rfl, ?_⟩
    rw [← act_mul, ← act_mul, hf1, act_Sm]
    exact hred

/-! ### Roots of β² ≡ −n (mod m) give primitive representations of m -/

theorem app_app_inv (γ : ℤ × ℤ × ℤ × ℤ) (h : det γ = 1) (u : ℤ × ℤ) : app γ (app (inv γ) u) = u := by
  simp only [app, inv, det] at h ⊢
  refine Prod.ext ?_ ?_ <;> simp only
  · linear_combination u.1 * h
  · linear_combination u.2 * h

/-- det(v, w) = v₁w₂ − v₂w₁. -/
def det2 (v w : ℤ × ℤ) : ℤ := v.1 * w.2 - v.2 * w.1

theorem polar_self (t : ℤ × ℤ × ℤ) (v : ℤ × ℤ) : polar t v v = 2 * ev t v := by
  simp only [polar, ev, fv]; ring

theorem polar_add_right (t : ℤ × ℤ × ℤ) (v w d : ℤ × ℤ) :
    polar t v (w + d) = polar t v w + polar t v d := by
  simp only [polar, Prod.fst_add, Prod.snd_add]; ring

theorem polar_smul_right (t : ℤ × ℤ × ℤ) (v w : ℤ × ℤ) (k : ℤ) :
    polar t v (k • w) = k * polar t v w := by
  simp only [polar, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- **The middle coefficient is determined mod 2m**: if det(v, w) = det(v, w') = 1 and Q_t(v) = m, then
B_t(v, w') ≡ B_t(v, w) (mod 2m). -/
theorem polar_congr (t : ℤ × ℤ × ℤ) {v w w' : ℤ × ℤ} (hw : det2 v w = 1) (hw' : det2 v w' = 1) :
    ∃ k : ℤ, polar t v w' = polar t v w + 2 * k * ev t v := by
  set d := w' - w
  have hd : det2 v d = 0 := by simp only [det2, d, Prod.fst_sub, Prod.snd_sub] at hw hw' ⊢; linarith
  -- Cramer: d = det(d, w) v + det(v, d) w
  set k := d.1 * w.2 - d.2 * w.1
  have hdk : d = k • v := by
    simp only [det2] at hw hd
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, k]
    · linear_combination (-d.1) * hw + w.1 * hd
    · linear_combination (-d.2) * hw + w.2 * hd
  refine ⟨k, ?_⟩
  have : w' = w + d := by simp [d]
  rw [this, polar_add_right, hdk, polar_smul_right, polar_self]
  ring

theorem prim_of_no_prime {a b c : ℤ}
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → (p : ℤ) ∣ b → (p : ℤ) ∣ c → False) : prim (a, b, c) := by
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hdg : (p : ℤ) ∣ (Int.gcd (Int.gcd a b) c : ℤ) := Int.natCast_dvd_natCast.mpr hpd
  have h12 : (p : ℤ) ∣ (Int.gcd a b : ℤ) := hdg.trans (Int.gcd_dvd_left _ _)
  exact h p hp (h12.trans (Int.gcd_dvd_left _ _)) (h12.trans (Int.gcd_dvd_right _ _))
    (hdg.trans (Int.gcd_dvd_right _ _))

/-- The roots β ∈ [0, m) of β² ≡ −n (mod m). -/
def rootsF (n m : ℕ) : Finset ℕ := (Finset.range m).filter (fun β => (m : ℤ) ∣ (β : ℤ) ^ 2 + n)

/-- The form (m, 2β, (β² + n)/m). -/
def rootForm (n m β : ℕ) : ℤ × ℤ × ℤ := (m, 2 * β, ((β : ℤ) ^ 2 + n) / m)

theorem rootForm_disc {n m β : ℕ} (hm : 0 < m) (hβ : (m : ℤ) ∣ (β : ℤ) ^ 2 + n) :
    disc (rootForm n m β) = -4 * (n : ℤ) := by
  obtain ⟨c, hc⟩ := hβ
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [disc, rootForm, hc, Int.mul_ediv_cancel_left _ hm0]
  linear_combination 4 * hc

theorem rootForm_prim {n m β : ℕ} (hcop : Nat.Coprime m (4 * n)) (hβ : (m : ℤ) ∣ (β : ℤ) ^ 2 + n) :
    prim (rootForm n m β) := by
  obtain ⟨c, hc⟩ := hβ
  apply prim_of_no_prime
  intro p hp h1 h2 h3
  have hm0 : (m : ℤ) ≠ 0 := by
    intro h; rw [h] at h1; simp at h1
    rw [show m = 0 by exact_mod_cast h, Nat.coprime_zero_left] at hcop; omega
  simp only [hc, Int.mul_ediv_cancel_left _ hm0] at h1 h2 h3
  have hpm : p ∣ m := by exact_mod_cast h1
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : 2 ∣ Nat.gcd m (4 * n) := Nat.dvd_gcd hpm (Dvd.intro (2 * n) (by ring))
    rw [hcop] at this; omega
  have hpβ : (p : ℤ) ∣ β := by
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2 with h | h
    · exfalso
      have : p ∣ 2 := by exact_mod_cast h
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    · exact h
  have hpn : (p : ℤ) ∣ n := by
    have : (n : ℤ) = m * c - β ^ 2 := by linarith
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_pow hpβ two_ne_zero)
  have hpn' : p ∣ 4 * n := Dvd.dvd.mul_left (by exact_mod_cast hpn) 4
  have := Nat.dvd_gcd hpm hpn'
  rw [hcop] at this
  exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one this)

theorem ev_smul (t : ℤ × ℤ × ℤ) (k : ℤ) (v : ℤ × ℤ) : ev t (k • v) = k ^ 2 * ev t v := by
  simp only [ev, fv, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem ev_neg (t : ℤ × ℤ × ℤ) (v : ℤ × ℤ) : ev t (-v) = ev t v := by
  simp only [ev, fv, Prod.fst_neg, Prod.snd_neg]; ring

theorem polar_neg_neg (t : ℤ × ℤ × ℤ) (v w : ℤ × ℤ) : polar t (-v) (-w) = polar t v w := by
  simp only [polar, Prod.fst_neg, Prod.snd_neg]; ring

theorem det2_neg_neg (v w : ℤ × ℤ) : det2 (-v) (-w) = det2 v w := by
  simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring

/-- The columns of γ⁻¹. -/
def vcol (γ : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ := app (inv γ) (1, 0)
def wcol (γ : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ := app (inv γ) (0, 1)

theorem det2_cols (γ : ℤ × ℤ × ℤ × ℤ) : det2 (vcol γ) (wcol γ) = det γ := by
  simp only [det2, vcol, wcol, app, inv, det]; ring

theorem ev_vcol (f : ℤ × ℤ × ℤ) (γ : ℤ × ℤ × ℤ × ℤ) (h : det γ = 1) : ev (act f γ) (vcol γ) = f.1 := by
  rw [vcol, ev_act, app_app_inv γ h]; simp [ev, fv]

theorem polar_cols (f : ℤ × ℤ × ℤ) (γ : ℤ × ℤ × ℤ × ℤ) (h : det γ = 1) :
    polar (act f γ) (vcol γ) (wcol γ) = f.2.1 := by
  rw [vcol, wcol, polar_act, app_app_inv γ h, app_app_inv γ h]; simp [polar]

theorem gcd_of_det2 {v w : ℤ × ℤ} (h : det2 v w = 1) : Int.gcd v.1 v.2 = 1 :=
  Int.isCoprime_iff_gcd_eq_one.mp ⟨w.2, -w.1, by simp only [det2] at h; linarith⟩

theorem gcd_smul_prim {g : ℕ} {v : ℤ × ℤ} (hv : Int.gcd v.1 v.2 = 1) (ε : Bool) :
    Int.gcd ((g : ℤ) • (if ε then v else -v)).1 ((g : ℤ) • (if ε then v else -v)).2 = g := by
  cases ε <;> simp [Int.gcd_mul_left, hv]

theorem finite_repSet {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    {p : (ℤ × ℤ × ℤ) × (ℤ × ℤ) | IsReducedForm n p.1.1 p.1.2.1 p.1.2.2 ∧
      LeanClassics.IdonealDirichlet.formEval p.1 p.2 = m}.Finite := by
  refine ((finite_reduced hn).prod ((finite_reduced hn).biUnion fun t ht => finite_fv_eq hn ht m)).subset ?_
  rintro ⟨t, v⟩ ⟨ht, hv⟩
  exact ⟨ht, Set.mem_biUnion ht hv⟩

/-- The divisors g of m with g² ∣ m. -/
def sqDivs (m : ℕ) : Finset ℕ := m.divisors.filter (fun g => g ^ 2 ∣ m)

theorem eq_of_polar {β β' m : ℕ} (hβ : β < m) (hβ' : β' < m) {k : ℤ}
    (h : (2 * β' : ℤ) = 2 * β + 2 * k * m) : β = β' := by
  have h1 : (β' : ℤ) = β + k * m := by linarith
  have h2 : (β' : ℤ) % m = (β : ℤ) % m := by rw [h1, Int.add_mul_emod_self_right]
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hβ'),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hβ)] at h2
  exact_mod_cast h2.symm

open LeanClassics.IdonealDirichlet in
/-- **(A), counting step**: for m ≥ 1 coprime to 4n, repCount n m ≥ 2·Σ_{g² ∣ m} #{β mod m/g² : β² ≡ −n}.
Each root β of m' = m/g² gives the form (m', 2β, ·); reduce it by γ; then (t, ±g·γ⁻¹e₁) represents m, and these
are distinct: g = gcd of the vector, and β is recovered mod m' from the middle coefficient (`polar_congr`). -/
theorem repCount_ge {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m (4 * n)) :
    2 * ∑ g ∈ sqDivs m, (rootsF n (m / g ^ 2)).card ≤ repCount n m := by
  classical
  have hex : ∀ m' β : ℕ, 0 < m' → Nat.Coprime m' (4 * n) → β ∈ rootsF n m' →
      ∃ γ, det γ = 1 ∧ IsReducedForm n (act (rootForm n m' β) γ).1 (act (rootForm n m' β) γ).2.1
        (act (rootForm n m' β) γ).2.2 := by
    intro m' β hm' hc hβ
    have hβ' := (Finset.mem_filter.mp hβ).2
    exact exists_reduce hn _ (rootForm n m' β) rfl (by simp only [rootForm]; exact_mod_cast hm')
      (rootForm_disc hm' hβ') (rootForm_prim hc hβ')
  choose! Γ hΓdet hΓred using hex
  set D := (sqDivs m).sigma (fun g => rootsF n (m / g ^ 2) ×ˢ (Finset.univ : Finset Bool))
  have hcardD : D.card = 2 * ∑ g ∈ sqDivs m, (rootsF n (m / g ^ 2)).card := by
    rw [Finset.card_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  -- facts about members of D
  have hmemD : ∀ x ∈ D, x.1 ^ 2 ∣ m ∧ 0 < m / x.1 ^ 2 ∧ Nat.Coprime (m / x.1 ^ 2) (4 * n) ∧
      x.2.1 ∈ rootsF n (m / x.1 ^ 2) ∧ 0 < x.1 := by
    intro x hx
    obtain ⟨hg, hβ⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hgd, hg2⟩ := Finset.mem_filter.mp hg
    have hg0 : 0 < x.1 := Nat.pos_of_mem_divisors hgd
    refine ⟨hg2, Nat.div_pos (Nat.le_of_dvd hm hg2) (by positivity),
      Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hg2) hcop, (Finset.mem_product.mp hβ).1, hg0⟩
  let Φ : (Σ _ : ℕ, ℕ × Bool) → (ℤ × ℤ × ℤ) × (ℤ × ℤ) := fun x =>
    (act (rootForm n (m / x.1 ^ 2) x.2.1) (Γ (m / x.1 ^ 2) x.2.1),
      (x.1 : ℤ) • (if x.2.2 then vcol (Γ (m / x.1 ^ 2) x.2.1) else -vcol (Γ (m / x.1 ^ 2) x.2.1)))
  have hmaps : ∀ x ∈ (D : Set (Σ _ : ℕ, ℕ × Bool)), Φ x ∈ {p : (ℤ × ℤ × ℤ) × (ℤ × ℤ) |
      IsReducedForm n p.1.1 p.1.2.1 p.1.2.2 ∧ formEval p.1 p.2 = m} := by
    intro x hx
    obtain ⟨hg2, hm', hc', hβ, hg0⟩ := hmemD x hx
    have hdet := hΓdet _ _ hm' hc' hβ
    refine ⟨hΓred _ _ hm' hc' hβ, ?_⟩
    show ev _ _ = _
    have hev : ev (act (rootForm n (m / x.1 ^ 2) x.2.1) (Γ (m / x.1 ^ 2) x.2.1))
        (if x.2.2 then vcol (Γ (m / x.1 ^ 2) x.2.1) else -vcol (Γ (m / x.1 ^ 2) x.2.1)) = (m / x.1 ^ 2 : ℕ) := by
      split_ifs
      · rw [ev_vcol _ _ hdet]; rfl
      · rw [ev_neg, ev_vcol _ _ hdet]; rfl
    rw [ev_smul, hev, mul_comm]
    have := Nat.div_mul_cancel hg2
    exact_mod_cast this
  have hinj : Set.InjOn Φ (D : Set (Σ _ : ℕ, ℕ × Bool)) := by
    rintro ⟨g, β, b⟩ hx ⟨g', β', b'⟩ hy hxy
    obtain ⟨hg2, hm', hc', hβ, hg0⟩ := hmemD _ hx
    obtain ⟨hg2', hm'', hc'', hβ', hg0'⟩ := hmemD _ hy
    simp only at hg2 hm' hc' hβ hg0 hg2' hm'' hc'' hβ' hg0'
    have hdx := hΓdet _ _ hm' hc' hβ
    have hdy := hΓdet _ _ hm'' hc'' hβ'
    simp only [Φ, Prod.mk.injEq] at hxy
    obtain ⟨ht, hv⟩ := hxy
    have hgx := gcd_smul_prim (g := g) (gcd_of_det2 (by rw [det2_cols, hdx])) b
    have hgy := gcd_smul_prim (g := g') (gcd_of_det2 (by rw [det2_cols, hdy])) b'
    rw [hv] at hgx
    have hgg : g = g' := by rw [← hgx, hgy]
    subst hgg
    have hg0z : (g : ℤ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hv' := smul_right_injective (ℤ × ℤ) hg0z hv
    set m' := m / g ^ 2
    set γ := Γ m' β
    set γ' := Γ m' β'
    set t := act (rootForm n m' β) γ
    have hpw : polar t (vcol γ) (wcol γ) = 2 * β := by
      rw [polar_cols _ _ hdx]; rfl
    have hpw' : polar t (vcol γ') (wcol γ') = 2 * β' := by
      rw [show t = act (rootForm n m' β') γ' from ht, polar_cols _ _ hdy]; rfl
    have hevt : ev t (vcol γ) = m' := by rw [ev_vcol _ _ hdx]; rfl
    have hβlt : β < m' := Finset.mem_range.mp (Finset.mem_filter.mp hβ).1
    have hβlt' : β' < m' := Finset.mem_range.mp (Finset.mem_filter.mp hβ').1
    have hw : det2 (vcol γ) (wcol γ) = 1 := by rw [det2_cols, hdx]
    have hw' : det2 (vcol γ') (wcol γ') = 1 := by rw [det2_cols, hdy]
    by_cases hbb : b = b'
    · subst hbb
      have hvv : vcol γ = vcol γ' := by cases b <;> simpa using hv'
      rw [← hvv] at hw' hpw'
      obtain ⟨k, hk⟩ := polar_congr t hw hw'
      rw [hpw', hpw, hevt] at hk
      have := eq_of_polar hβlt hβlt' (k := k) (by linarith)
      subst this
      rfl
    · have hvv : vcol γ = -vcol γ' := by
        cases b <;> cases b'
        · exact absurd rfl hbb
        · simp at hv'; rw [← hv', neg_neg]
        · simpa using hv'
        · exact absurd rfl hbb
      have hw'' : det2 (vcol γ) (-wcol γ') = 1 := by rw [hvv, det2_neg_neg, hw']
      have hp'' : polar t (vcol γ) (-wcol γ') = 2 * β' := by rw [hvv, polar_neg_neg, hpw']
      obtain ⟨k, hk⟩ := polar_congr t hw hw''
      rw [hp'', hpw, hevt] at hk
      have hbeq := eq_of_polar hβlt hβlt' (k := k) (by linarith)
      subst hbeq
      exfalso
      have h0 : vcol γ = 0 := by
        have h2 : (2 : ℤ) • vcol γ = 0 := by rw [two_smul]; nth_rewrite 2 [hvv]; exact add_neg_cancel _
        exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
      rw [h0] at hevt
      simp [ev, fv] at hevt
      omega
  have hle := Set.ncard_le_ncard_of_injOn Φ hmaps hinj (finite_repSet hn m)
  rw [Set.ncard_coe_finset, hcardD] at hle
  exact hle

/-! ### The character side and root counts -/

section chi

open LeanClassics.IdonealKronecker

variable (n : ℕ) [NeZero n]

/-- Re χ_{−4n}(d). -/
def chiR (d : ℕ) : ℝ := (kroneckerChar n d).re

theorem chi_im (d : ℕ) : (kroneckerChar n d).im = 0 := by
  by_cases hu : IsUnit (d : ZMod (4 * n))
  · have : (d : ZMod (4 * n)) = (hu.unit : ZMod (4 * n)) := rfl
    rw [this, kroneckerChar_apply_unit]
    simp
  · rw [MulChar.map_nonunit _ hu]; simp

theorem chi_eq (d : ℕ) : kroneckerChar n d = (chiR n d : ℂ) :=
  Complex.ext (by simp [chiR]) (by simp [chi_im])

theorem chiR_mul (a b : ℕ) : chiR n (a * b) = chiR n a * chiR n b := by
  have h : kroneckerChar n ((a * b : ℕ) : ZMod (4 * n)) = kroneckerChar n a * kroneckerChar n b := by
    rw [Nat.cast_mul, map_mul]
  rw [chi_eq, chi_eq, chi_eq] at h
  exact_mod_cast h

theorem chiR_one : chiR n 1 = 1 := by simp [chiR]

theorem chiR_pow (a k : ℕ) : chiR n (a ^ k) = chiR n a ^ k := by
  induction k with
  | zero => simp [chiR_one]
  | succ k ih => rw [pow_succ, chiR_mul, ih, pow_succ]

/-- At an odd prime p ∤ 4n, χ(p) = J(−n | p). -/
theorem chiR_prime {p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p (4 * n)) :
    chiR n p = (jacobiSym (-(n : ℤ)) p : ℝ) := by
  have hu : IsUnit (p : ZMod (4 * n)) := (ZMod.isUnit_iff_coprime p (4 * n)).mpr hcop
  have hodd : Odd p := by
    rcases hp.eq_two_or_odd' with h | h
    · subst h
      exfalso
      have : 2 ∣ Nat.gcd 2 (4 * n) := Nat.dvd_gcd dvd_rfl (Dvd.intro (2 * n) (by ring))
      rw [hcop] at this; omega
    · exact h
  have : (p : ZMod (4 * n)) = (hu.unit : ZMod (4 * n)) := rfl
  rw [chiR, this, kroneckerChar_apply_unit, IsUnit.unit_spec, ZMod.val_natCast, jac_mod n p hodd]
  simp

/-- If χ(p) = 1 at a prime p ∤ 4n, then −n is a nonzero square mod p. -/
theorem exists_root_mod_p {p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p (4 * n)) (h1 : chiR n p = 1) :
    ∃ x : ℤ, (p : ℤ) ∣ x ^ 2 + n ∧ ¬ (p : ℤ) ∣ x := by
  have := Fact.mk hp
  have hJ : jacobiSym (-(n : ℤ)) p = 1 := by
    have := chiR_prime n hp hcop; rw [h1] at this; exact_mod_cast this.symm
  have hpn : ¬ p ∣ n := fun h => by
    have := Nat.dvd_gcd (dvd_refl p) (Dvd.dvd.mul_left h 4)
    rw [hcop] at this; exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one this)
  have hne : ((-(n : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_neg]
    exact fun h => hpn (by exact_mod_cast h)
  rw [← jacobiSym.legendreSym.to_jacobiSym] at hJ
  obtain ⟨r, hr⟩ := (legendreSym.eq_one_iff p hne).mp hJ
  refine ⟨(r.val : ℤ), ?_, ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hr]
    push_cast; ring
  · intro hd
    apply hne
    rw [hr]
    have : (r : ZMod p) = 0 := by
      rw [← ZMod.natCast_zmod_val r]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd |>.symm ▸ by push_cast; rfl
    rw [this, mul_zero]

end chi

/-- **Hensel lift**: a root of x² ≡ −n mod an odd prime p with p ∤ x lifts to every p^(j+1). -/
theorem hensel_lift {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {x : ℤ} (hx : (p : ℤ) ∣ x ^ 2 + n)
    (hpx : ¬ (p : ℤ) ∣ x) : ∀ j : ℕ, ∃ y : ℤ, (p : ℤ) ^ (j + 1) ∣ y ^ 2 + n ∧ ¬ (p : ℤ) ∣ y := by
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro j
  induction j with
  | zero => exact ⟨x, by simpa using hx, hpx⟩
  | succ j ih =>
    obtain ⟨y, ⟨t, ht⟩, hpy⟩ := ih
    have h2y : ¬ (p : ℤ) ∣ 2 * y := by
      intro h
      rcases hpr.dvd_or_dvd h with h' | h'
      · have : p ∣ 2 := by exact_mod_cast h'
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
      · exact hpy h'
    obtain ⟨u, v, huv⟩ := (Irreducible.coprime_iff_not_dvd hpr.irreducible).mpr h2y
    set s := -t * v
    refine ⟨y + (p : ℤ) ^ (j + 1) * s, ⟨t * u + (p : ℤ) ^ j * s ^ 2, ?_⟩, ?_⟩
    · have e : (y + (p : ℤ) ^ (j + 1) * s) ^ 2 + n
          = (y ^ 2 + n) + (p : ℤ) ^ (j + 1) * (2 * y * s) + (p : ℤ) ^ (2 * j + 2) * s ^ 2 := by ring
      rw [e, ht]
      have h1 : t + 2 * y * s = t * u * p := by simp only [s]; linear_combination (-t) * huv
      linear_combination (p : ℤ) ^ (j + 1) * h1
    · intro h
      apply hpy
      have : (p : ℤ) ∣ (p : ℤ) ^ (j + 1) * s := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
      have := (Int.dvd_add_left this).mp h
      exact this

theorem two_le_card_rootsF {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {x : ℤ} (hx : (p : ℤ) ∣ x ^ 2 + n)
    (hpx : ¬ (p : ℤ) ∣ x) (j : ℕ) : 2 ≤ (rootsF n (p ^ (j + 1))).card := by
  obtain ⟨y, hy, hpy⟩ := hensel_lift hp hp2 hx hpx j
  set M : ℤ := (p : ℤ) ^ (j + 1)
  have hM : 0 < M := pow_pos (by exact_mod_cast hp.pos) _
  have hMn : ((p ^ (j + 1) : ℕ) : ℤ) = M := by push_cast; rfl
  set β1 := (y % M).toNat
  set β2 := ((-y) % M).toNat
  have hβ1 : (β1 : ℤ) = y % M := Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')
  have hβ2 : (β2 : ℤ) = (-y) % M := Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')
  have hroot : ∀ z : ℤ, M ∣ z ^ 2 + n → ((z % M).toNat ∈ rootsF n (p ^ (j + 1))) := by
    intro z hz
    have hz' : ((z % M).toNat : ℤ) = z % M := Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · have : z % M < M := Int.emod_lt_of_pos _ hM
      have : ((z % M).toNat : ℤ) < ((p ^ (j + 1) : ℕ) : ℤ) := by rw [hz', hMn]; exact this
      exact_mod_cast this
    · rw [hMn, hz']
      have h := ((Int.mod_modEq z M).pow 2).add_right (n : ℤ)
      have h3 := dvd_sub hz (Int.ModEq.dvd h)
      rwa [sub_sub_cancel] at h3
  have hm1 := hroot y hy
  have hm2 := hroot (-y) (by rw [neg_sq]; exact hy)
  have hne : β1 ≠ β2 := by
    intro h
    have h' : y % M = (-y) % M := by rw [← hβ1, ← hβ2, h]
    have hd : M ∣ -y - y := Int.ModEq.dvd h'
    have hpd : (p : ℤ) ∣ 2 * y := by
      have : (p : ℤ) ∣ M := dvd_pow_self _ (by omega)
      have := this.trans hd
      rw [show -y - y = -(2 * y) by ring, Int.dvd_neg] at this
      exact this
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hpd with h2 | h2
    · have : p ∣ 2 := by exact_mod_cast h2
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    · exact hpy h2
  calc 2 = ({β1, β2} : Finset ℕ).card := (Finset.card_pair hne).symm
    _ ≤ _ := Finset.card_le_card (by
        intro b hb
        rcases Finset.mem_insert.mp hb with h | h
        · rw [h]; exact hm1
        · rw [Finset.mem_singleton.mp h]; exact hm2)

theorem rootsF_one (n : ℕ) : (rootsF n 1).card = 1 := by
  have : rootsF n 1 = {0} := by
    ext β; simp [rootsF]
  rw [this, Finset.card_singleton]

theorem mem_rootsF {n m β : ℕ} : β ∈ rootsF n m ↔ β < m ∧ (m : ℤ) ∣ (β : ℤ) ^ 2 + n := by
  simp [rootsF, Finset.mem_filter]

/-- **CRT**: #roots(ab) ≥ #roots(a)·#roots(b) for coprime a, b. -/
theorem card_rootsF_mul {n a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    (rootsF n a).card * (rootsF n b).card ≤ (rootsF n (a * b)).card := by
  classical
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun xy => (Nat.chineseRemainder hab xy.1 xy.2 : ℕ)) ?_ ?_
  · intro xy hxy
    rw [Finset.mem_coe, Finset.mem_product] at hxy
    obtain ⟨hx, hy⟩ := hxy
    rw [mem_rootsF] at hx hy
    set z := (Nat.chineseRemainder hab xy.1 xy.2 : ℕ)
    have hz := (Nat.chineseRemainder hab xy.1 xy.2).2
    rw [Finset.mem_coe, mem_rootsF]
    refine ⟨Nat.chineseRemainder_lt_mul hab _ _ ha.ne' hb.ne', ?_⟩
    have hroot : ∀ {c x : ℕ}, (z : ℤ) ≡ x [ZMOD c] → (c : ℤ) ∣ (x : ℤ) ^ 2 + n → (c : ℤ) ∣ (z : ℤ) ^ 2 + n := by
      intro c x hzc hc
      have h3 := dvd_sub hc (Int.ModEq.dvd ((hzc.pow 2).add_right (n : ℤ)))
      rwa [sub_sub_cancel] at h3
    have hA := hroot (Int.natCast_modEq_iff.mpr hz.1) hx.2
    have hB := hroot (Int.natCast_modEq_iff.mpr hz.2) hy.2
    push_cast
    exact (Nat.isCoprime_iff_coprime.mpr hab).mul_dvd hA hB
  · intro xy hxy xy' hxy' he
    rw [Finset.mem_coe, Finset.mem_product, mem_rootsF, mem_rootsF] at hxy hxy'
    have h1 := (Nat.chineseRemainder hab xy.1 xy.2).2
    have h2 := (Nat.chineseRemainder hab xy'.1 xy'.2).2
    simp only at he
    rw [he] at h1
    refine Prod.ext ?_ ?_
    · have := h1.1.symm.trans h2.1
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hxy.1.1, Nat.mod_eq_of_lt hxy'.1.1] at this
    · have := h1.2.symm.trans h2.2
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hxy.2.1, Nat.mod_eq_of_lt hxy'.2.1] at this

/-- F(m) = Σ_{g² ∣ m} #roots(m/g²). -/
def Fsum (n m : ℕ) : ℕ := ∑ g ∈ sqDivs m, (rootsF n (m / g ^ 2)).card

theorem mem_sqDivs {m g : ℕ} : g ∈ sqDivs m ↔ g ∣ m ∧ m ≠ 0 ∧ g ^ 2 ∣ m := by
  simp [sqDivs, Nat.mem_divisors, and_assoc]

/-- F is supermultiplicative on coprime arguments. -/
theorem Fsum_mul {n a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    Fsum n a * Fsum n b ≤ Fsum n (a * b) := by
  classical
  unfold Fsum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hinj : Set.InjOn (fun gg : ℕ × ℕ => gg.1 * gg.2) (sqDivs a ×ˢ sqDivs b : Finset (ℕ × ℕ)) := by
    rintro ⟨g1, g2⟩ h1 ⟨g1', g2'⟩ h1' he
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_sqDivs] at h1 h1'
    simp only at he
    have hc2 : Nat.Coprime g2 a := Nat.Coprime.coprime_dvd_left h1.2.1 hab.symm
    have hc2' : Nat.Coprime g2' a := Nat.Coprime.coprime_dvd_left h1'.2.1 hab.symm
    have hg1 : g1 = g1' := by
      have e1 := Nat.Coprime.gcd_mul_right_cancel g1 hc2
      have e2 := Nat.Coprime.gcd_mul_right_cancel g1' hc2'
      rw [Nat.gcd_eq_left h1.1.1] at e1
      rw [Nat.gcd_eq_left h1'.1.1] at e2
      rw [← e1, ← e2, he]
    subst hg1
    have hg0 : 0 < g1 := Nat.pos_of_dvd_of_pos h1.1.1 ha
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hg0 he)
  calc ∑ x ∈ sqDivs a ×ˢ sqDivs b, (rootsF n (a / x.1 ^ 2)).card * (rootsF n (b / x.2 ^ 2)).card
      ≤ ∑ x ∈ sqDivs a ×ˢ sqDivs b, (rootsF n (a * b / (x.1 * x.2) ^ 2)).card := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [Finset.mem_product, mem_sqDivs, mem_sqDivs] at hx
        have hda := hx.1.2.2
        have hdb := hx.2.2.2
        have e : a * b / (x.1 * x.2) ^ 2 = (a / x.1 ^ 2) * (b / x.2 ^ 2) := by
          rw [mul_pow, Nat.div_mul_div_comm hda hdb]
        rw [e]
        exact card_rootsF_mul (Nat.div_pos (Nat.le_of_dvd ha hda) (by
            have := Nat.pos_of_dvd_of_pos hx.1.1 ha; positivity))
          (Nat.div_pos (Nat.le_of_dvd hb hdb) (by have := Nat.pos_of_dvd_of_pos hx.2.1 hb; positivity))
          (Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hda)
            (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hdb) hab))
    _ = ∑ g ∈ (sqDivs a ×ˢ sqDivs b).image (fun gg : ℕ × ℕ => gg.1 * gg.2),
          (rootsF n (a * b / g ^ 2)).card :=
        (Finset.sum_image (f := fun g => (rootsF n (a * b / g ^ 2)).card) hinj).symm
    _ ≤ ∑ g ∈ sqDivs (a * b), (rootsF n (a * b / g ^ 2)).card := by
        refine Finset.sum_le_sum_of_subset fun g hg => ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
        rw [Finset.mem_product, mem_sqDivs, mem_sqDivs] at hx
        rw [mem_sqDivs]
        exact ⟨mul_dvd_mul hx.1.1 hx.2.1, by positivity, by rw [mul_pow]; exact mul_dvd_mul hx.1.2.2 hx.2.2.2⟩

/-- S(e) = Σ_{j ≤ e/2} #roots(p^(e − 2j)) ≤ F(p^e). -/
def Ssum (n p e : ℕ) : ℕ := ∑ j ∈ Finset.range (e / 2 + 1), (rootsF n (p ^ (e - 2 * j))).card

theorem Ssum_le_Fsum {n p : ℕ} (hp : p.Prime) (e : ℕ) : Ssum n p e ≤ Fsum n (p ^ e) := by
  classical
  have hinj : Set.InjOn (fun j : ℕ => p ^ j) (Finset.range (e / 2 + 1) : Set ℕ) :=
    fun i _ j _ h => Nat.pow_right_injective hp.two_le h
  unfold Ssum Fsum
  calc ∑ j ∈ Finset.range (e / 2 + 1), (rootsF n (p ^ (e - 2 * j))).card
      = ∑ j ∈ Finset.range (e / 2 + 1), (rootsF n (p ^ e / (p ^ j) ^ 2)).card := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [← pow_mul, mul_comm j 2, Nat.pow_div (by omega) hp.pos]
    _ = ∑ g ∈ (Finset.range (e / 2 + 1)).image (fun j => p ^ j), (rootsF n (p ^ e / g ^ 2)).card :=
        (Finset.sum_image (f := fun g => (rootsF n (p ^ e / g ^ 2)).card) hinj).symm
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset fun g hg => ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hg
        rw [Finset.mem_range] at hj
        rw [mem_sqDivs]
        refine ⟨pow_dvd_pow p (by omega), (pow_pos hp.pos e).ne', ?_⟩
        rw [← pow_mul]; exact pow_dvd_pow p (by omega)

theorem Ssum_succ_succ (n p e : ℕ) :
    Ssum n p (e + 2) = (rootsF n (p ^ (e + 2))).card + Ssum n p e := by
  unfold Ssum
  rw [show (e + 2) / 2 + 1 = (e / 2 + 1) + 1 by omega, Finset.sum_range_succ']
  simp only [mul_zero, Nat.sub_zero, show ∀ j, e + 2 - 2 * (j + 1) = e - 2 * j from fun j => by omega]
  rw [add_comm]

section count

open LeanClassics.IdonealKronecker LeanClassics.IdonealDirichlet

variable (n : ℕ) [NeZero n]

/-- G(m) = Σ_{d ∣ m} Re χ(d). -/
def Gsum (m : ℕ) : ℝ := ∑ d ∈ m.divisors, chiR n d

theorem chiR_prime_cases {p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p (4 * n)) :
    chiR n p = 1 ∨ chiR n p = -1 := by
  rw [chiR_prime n hp hcop]
  have hnp : Nat.Coprime n p := (Nat.Coprime.coprime_dvd_right (dvd_mul_left n 4) hcop).symm
  have hg : Int.gcd (-(n : ℤ)) p = 1 := by
    simp only [Int.gcd, Int.natAbs_neg, Int.natAbs_natCast]; exact hnp
  rcases jacobiSym.eq_one_or_neg_one hg with h | h <;> simp [h]

theorem Gsum_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    Gsum n (p ^ e) = ∑ i ∈ Finset.range (e + 1), chiR n p ^ i := by
  rw [Gsum, Nat.sum_divisors_prime_pow hp]
  simp [chiR_pow]

theorem sum_neg_one_pow (e : ℕ) : ∑ i ∈ Finset.range (e + 1), (-1 : ℝ) ^ i = if Even e then 1 else 0 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd e with he | he
    · have : ¬ Even (e + 1) := Nat.not_even_iff_odd.mpr he.add_one
      simp [he, this, pow_succ, he.neg_one_pow]
    · have : Even (e + 1) := he.add_one
      simp [Nat.not_even_iff_odd.mpr he, this, pow_succ, he.neg_one_pow]

omit [NeZero n] in
theorem Ssum_zero (p : ℕ) : Ssum n p 0 = 1 := by
  simp [Ssum, rootsF_one]

omit [NeZero n] in
theorem Ssum_ge_succ {p : ℕ} (h2 : ∀ k, 2 ≤ (rootsF n (p ^ (k + 1))).card) :
    ∀ e, e + 1 ≤ Ssum n p e := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    match e with
    | 0 => rw [Ssum_zero]
    | 1 => simpa [Ssum] using h2 0
    | e + 2 =>
      rw [Ssum_succ_succ]
      have := ih e (by omega)
      have h : 2 ≤ (rootsF n (p ^ (e + 2))).card := h2 (e + 1)
      omega

omit [NeZero n] in
theorem Ssum_ge_even (p : ℕ) : ∀ e, (if Even e then 1 else 0) ≤ Ssum n p e := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    match e with
    | 0 => rw [Ssum_zero]; simp
    | 1 => simp
    | e + 2 =>
      rw [Ssum_succ_succ]
      have := ih e (by omega)
      have he : Even (e + 2) ↔ Even e := by simp [Nat.even_add]
      by_cases h : Even e
      · simp [h, he] at this ⊢; omega
      · simp [h, he]

/-- Re χ as an arithmetic function. -/
def chiAF : ArithmeticFunction ℝ := ⟨fun d => if d = 0 then 0 else chiR n d, by simp⟩

theorem chiAF_mult : (chiAF n).IsMultiplicative := by
  refine ⟨by simp [chiAF, chiR_one], fun {a b} _ => ?_⟩
  simp only [chiAF, ArithmeticFunction.coe_mk]
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  simp [ha, hb, chiR_mul]

theorem Gsum_eq (m : ℕ) :
    Gsum n m = ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) * chiAF n : ArithmeticFunction ℝ) m := by
  rw [ArithmeticFunction.coe_zeta_mul_apply, Gsum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp [chiAF, (Nat.pos_of_mem_divisors hd).ne']

theorem Gsum_mul {a b : ℕ} (hab : Nat.Coprime a b) : Gsum n (a * b) = Gsum n a * Gsum n b := by
  rw [Gsum_eq, Gsum_eq, Gsum_eq]
  exact (ArithmeticFunction.isMultiplicative_zeta.natCast.mul (chiAF_mult n)).map_mul_of_coprime hab

/-- **The character sum is dominated by the root count**: for m coprime to 4n,
0 ≤ Σ_{d ∣ m} Re χ(d) ≤ Σ_{g² ∣ m} #{β mod m/g² : β² ≡ −n}. Prime powers: Hensel; products: CRT. -/
theorem Gsum_le_Fsum : ∀ m : ℕ, Nat.Coprime m (4 * n) → 0 ≤ Gsum n m ∧ Gsum n m ≤ Fsum n m := by
  intro m
  induction m using Nat.recOnPrimeCoprime with
  | zero =>
    intro h
    rw [Nat.coprime_zero_left] at h
    have := NeZero.ne n; omega
  | prime_pow p e hp =>
    intro hcop
    have hpp : p.Prime := hp
    have hF := Ssum_le_Fsum (n := n) hpp e
    rw [Gsum_prime_pow n hpp]
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he
      rw [Ssum_zero] at hF
      simp only [zero_add, Finset.sum_range_one, pow_zero]
      exact ⟨zero_le_one, by exact_mod_cast hF⟩
    have hpc : Nat.Coprime p (4 * n) := Nat.Coprime.coprime_dvd_left (dvd_pow_self p he.ne') hcop
    have hp2 : p ≠ 2 := by
      rintro rfl
      have := Nat.dvd_gcd (dvd_refl 2) (Dvd.intro (2 * n) (by ring) : 2 ∣ 4 * n)
      rw [hpc] at this; omega
    rcases chiR_prime_cases n hpp hpc with h1 | h1
    · obtain ⟨x, hx, hpx⟩ := exists_root_mod_p n hpp hpc h1
      have hS := Ssum_ge_succ n (fun k => two_le_card_rootsF hpp hp2 hx hpx k) e
      rw [h1]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      refine ⟨by positivity, ?_⟩
      exact_mod_cast hS.trans hF
    · have hS := Ssum_ge_even n p e
      rw [h1, sum_neg_one_pow]
      refine ⟨by split_ifs <;> norm_num, ?_⟩
      have : ((if Even e then 1 else 0 : ℕ) : ℝ) ≤ Fsum n (p ^ e) := by exact_mod_cast hS.trans hF
      split_ifs at this ⊢ with h
      · simpa using this
      · simp
  | coprime a b ha hb hab iha ihb =>
    intro hcop
    obtain ⟨hGa, hFa⟩ := iha (Nat.Coprime.coprime_dvd_left (dvd_mul_right a b) hcop)
    obtain ⟨hGb, hFb⟩ := ihb (Nat.Coprime.coprime_dvd_left (dvd_mul_left b a) hcop)
    rw [Gsum_mul n hab]
    refine ⟨mul_nonneg hGa hGb, ?_⟩
    have hF := Fsum_mul (n := n) (by omega) (by omega) hab
    calc Gsum n a * Gsum n b ≤ (Fsum n a : ℝ) * Fsum n b :=
          mul_le_mul hFa hFb hGb (by positivity)
      _ ≤ Fsum n (a * b) := by exact_mod_cast hF

/-- **(A), proved: `RepLower n`** for every n ≥ 1. -/
theorem repLower : RepLower n := by
  intro m hm hcop
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have h1 := (Gsum_le_Fsum n m hcop).2
  have h2 := repCount_ge hn hm hcop
  have h2' : (2 * (Fsum n m : ℝ)) ≤ repCount n m := by exact_mod_cast h2
  show 2 * Gsum n m ≤ _
  linarith

end count

/-! ### The class number lower bound, with no named Prop left -/

open LeanClassics.IdonealDirichlet in
/-- **Dirichlet's class number lower bound for forms, proved**: h(−4n) ≥ (2√n/π)·Re L(1, χ_{−4n}) for n ≥ 2.
(A) `repLower`, (B) `IdonealGeom.geometricCount` and (C) `IdonealDirichlet.analytic_lower`. -/
theorem dirichletLowerForms : DirichletLowerForms :=
  LeanClassics.IdonealGeom.dirichletLower_of_repLower (fun n _ _ => repLower n)

open LeanClassics.IdonealDirichlet in
/-- **Every idoneal n is below d0**, with the class number input proved. The remaining inputs are the 7/8
half-plane hypothesis and `IdonealNumericCover`. -/
theorem idoneal_lt_d0_proved (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths)
    (hN : IdonealNumericCover) {n : ℕ} (hn : IsIdoneal n) : (n : ℝ) < LeanClassics.IdonealConsts.d0 :=
  idoneal_lt_d0_of_lower H dirichletLowerForms hN hn

open LeanClassics.IdonealDirichlet in
/-- **Every idoneal n is one of Euler's 65**, with the class number input proved. The remaining inputs are the
7/8 half-plane hypothesis, `IdonealNumericCover` and `IdonealSearchCertificate`. -/
theorem idoneal_mem_list65_proved (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths)
    (hN : IdonealNumericCover) (hS : IdonealSearchCertificate) {n : ℕ} (hn : IsIdoneal n) :
    n ∈ LeanClassics.IdonealConsts.idonealList65 :=
  idoneal_mem_list65_of_lower H dirichletLowerForms hN hS hn

end LeanClassics.IdonealRep
