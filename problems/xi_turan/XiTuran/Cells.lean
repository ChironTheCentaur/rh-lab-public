import XiTuran.Interval
import XiTuran.Reduction

/-!
# Cell checks: a sign certificate on an interval, by the mean-value form

For a function `F` with derivative `F'` and enclosures `FI`, `dFI` valid on `[0, ∞)`, a cell `[a, b]`
passes `cellOK` when `FI({m}) + dFI([a, b]) · [a − m, b − m]` lies below `0` (`m` the midpoint):
by the mean value theorem `F(u) = F(m) + F'(ξ)(u − m)`, so `F < 0` on the cell (`cellOK_sound`).
`listOK` chains cells over consecutive breakpoints (`listOK_sound`). The checks are `Bool`s,
evaluated by the kernel (`decide +kernel`).

Instances: `N3 = Φ'''Φ² − 3Φ''Φ'Φ + 2Φ'³` with derivative `dN3`, and `dN3` with derivative `ddN3`.
-/

open Real Set

namespace XiTuran

open LeanCert.Core LeanCert.Core.IntervalRat DeBruijnNewman

/-- An enclosure valid on `[0, ∞)`. -/
def Encl (F : ℝ → ℝ) (FI : IntervalRat → IntervalRat) : Prop :=
  ∀ (u : ℝ) (U : IntervalRat), u ∈ U → 0 ≤ u → F u ∈ FI U

/-- The cell test on `[a, b]`. -/
def cellOK (FI dFI : IntervalRat → IntervalRat) (a b : ℚ) : Bool :=
  if h : a ≤ b then
    decide (0 ≤ a) &&
    decide ((add (FI (singleton ((a + b) / 2)))
      (mul (dFI ⟨a, b, h⟩) ⟨a - (a + b) / 2, b - (a + b) / 2, by linarith⟩)).hi < 0)
  else false

theorem cellOK_sound {F F' : ℝ → ℝ} {FI dFI : IntervalRat → IntervalRat}
    (hd : ∀ u, HasDerivAt F (F' u) u) (hF : Encl F FI) (hF' : Encl F' dFI) {a b : ℚ}
    (h : cellOK FI dFI a b = true) {u : ℝ} (hu : u ∈ Icc (a : ℝ) b) : F u < 0 := by
  unfold cellOK at h
  split_ifs at h with hab
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ha0, hneg⟩ := h
  set m : ℚ := (a + b) / 2
  have ha0' : (0 : ℝ) ≤ a := by exact_mod_cast ha0
  have hm0 : (0 : ℝ) ≤ m := by simp only [m]; push_cast; linarith [hu.1, hu.2]
  have hFm : F m ∈ FI (singleton m) := hF _ _ (IntervalRat.mem_singleton m) hm0
  -- F u = F m + F'(ξ) (u − m) with ξ ∈ [a, b]
  obtain ⟨ξ, hξ, hFu⟩ : ∃ ξ ∈ Icc (a : ℝ) b, F u = F m + F' ξ * (u - m) := by
    rcases lt_trichotomy u m with hlt | heq | hgt
    · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope F F' hlt
        (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
      refine ⟨ξ, ⟨by linarith [hξ.1, hu.1], by
        have : (m : ℝ) ≤ b := by simp only [m]; push_cast; linarith [hu.1, hu.2]
        linarith [hξ.2]⟩, ?_⟩
      rw [he]; field_simp; ring
    · exact ⟨u, hu, by rw [heq]; ring⟩
    · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope F F' hgt
        (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
      refine ⟨ξ, ⟨by
        have : (a : ℝ) ≤ m := by simp only [m]; push_cast; linarith [hu.1, hu.2]
        linarith [hξ.1], by linarith [hξ.2, hu.2]⟩, ?_⟩
      rw [he]; field_simp; ring
  have hFξ : F' ξ ∈ dFI ⟨a, b, hab⟩ := hF' _ _ (by rw [mem_def]; exact hξ) (le_trans ha0' hξ.1)
  have hdu : u - m ∈ (⟨a - m, b - m, by linarith⟩ : IntervalRat) := by
    rw [mem_def]; push_cast; constructor <;> linarith [hu.1, hu.2]
  have hmem := mem_add hFm (mem_mul hFξ hdu)
  rw [← hFu] at hmem
  have : (F u) ≤ (((add (FI (singleton m)) (mul (dFI ⟨a, b, hab⟩) ⟨a - m, b - m, by linarith⟩)).hi : ℚ) : ℝ) :=
    hmem.2
  have hneg' : (((add (FI (singleton m)) (mul (dFI ⟨a, b, hab⟩) ⟨a - m, b - m, by linarith⟩)).hi : ℚ) : ℝ) < 0 := by
    exact_mod_cast hneg
  linarith

/-- All consecutive cells of a breakpoint list pass. -/
def listOK (FI dFI : IntervalRat → IntervalRat) : List ℚ → Bool
  | a :: b :: rest => cellOK FI dFI a b && listOK FI dFI (b :: rest)
  | _ => true

theorem listOK_sound {F F' : ℝ → ℝ} {FI dFI : IntervalRat → IntervalRat}
    (hd : ∀ u, HasDerivAt F (F' u) u) (hF : Encl F FI) (hF' : Encl F' dFI) :
    ∀ (a b : ℚ) (rest : List ℚ), listOK FI dFI (a :: b :: rest) = true →
      ∀ u ∈ Icc (a : ℝ) (((b :: rest).getLast (List.cons_ne_nil _ _)) : ℝ), F u < 0
  | a, b, [], h, u, hu => by
    simp only [listOK, Bool.and_true] at h
    exact cellOK_sound hd hF hF' h (by simpa using hu)
  | a, b, c :: rest, h, u, hu => by
    rw [listOK, Bool.and_eq_true] at h
    rcases le_total u b with hub | hub
    · exact cellOK_sound hd hF hF' h.1 ⟨hu.1, hub⟩
    · exact listOK_sound hd hF hF' b c rest h.2 u ⟨hub, by simpa using hu.2⟩

/-! ### The instances -/

/-- `Φ^{(k)}` enclosure. -/
def fI (k : ℕ) (U : IntervalRat) : IntervalRat := GI (q k) U

lemma rhoHat_lt_one : rhoHat NT < 1 := by decide +kernel

lemma encl_f (k : ℕ) : Encl (phiD k) (fI k) := fun u U hu hu0 =>
  mem_GI (q k) hu hu0 rhoHat_lt_one

/-- `dN3 = N3'`. -/
noncomputable def dN3 (u : ℝ) : ℝ :=
  phiD 4 u * phiD 0 u ^ 2 - phiD 3 u * phiD 1 u * phiD 0 u - 3 * phiD 2 u ^ 2 * phiD 0 u +
    3 * phiD 2 u * phiD 1 u ^ 2

/-- `ddN3 = N3''`. -/
noncomputable def ddN3 (u : ℝ) : ℝ :=
  phiD 5 u * phiD 0 u ^ 2 + phiD 4 u * phiD 1 u * phiD 0 u - 7 * phiD 3 u * phiD 2 u * phiD 0 u +
    2 * phiD 3 u * phiD 1 u ^ 2 + 3 * phiD 2 u ^ 2 * phiD 1 u

lemma hasDerivAt_N3 (u : ℝ) : HasDerivAt N3 (dN3 u) u := by
  have h0 := hasDerivAt_phiD 0 u
  have h1 := hasDerivAt_phiD 1 u
  have h2 := hasDerivAt_phiD 2 u
  have h3 := hasDerivAt_phiD 3 u
  have h := ((h3.mul (h0.pow 2)).sub (((h2.const_mul 3).mul h1).mul h0)).add ((h1.pow 3).const_mul 2)
  unfold N3 dN3
  convert h using 1
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply]
  norm_num <;> ring

lemma hasDerivAt_dN3 (u : ℝ) : HasDerivAt dN3 (ddN3 u) u := by
  have h0 := hasDerivAt_phiD 0 u
  have h1 := hasDerivAt_phiD 1 u
  have h2 := hasDerivAt_phiD 2 u
  have h3 := hasDerivAt_phiD 3 u
  have h4 := hasDerivAt_phiD 4 u
  have h := (((h4.mul (h0.pow 2)).sub ((h3.mul h1).mul h0)).sub (((h2.pow 2).const_mul 3).mul h0)).add
    (((h2.const_mul 3).mul (h1.pow 2)))
  unfold dN3 ddN3
  convert h using 1
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply]
  norm_num <;> ring

/-- Interval versions (the same polynomial expressions in interval arithmetic). -/
def N3I (U : IntervalRat) : IntervalRat :=
  let f0 := fI 0 U; let f1 := fI 1 U; let f2 := fI 2 U; let f3 := fI 3 U
  add (sub (mul f3 (mul f0 f0)) (mul (scale 3 (mul f2 f1)) f0)) (scale 2 (mul f1 (mul f1 f1)))

def dN3I (U : IntervalRat) : IntervalRat :=
  let f0 := fI 0 U; let f1 := fI 1 U; let f2 := fI 2 U; let f3 := fI 3 U; let f4 := fI 4 U
  add (sub (sub (mul f4 (mul f0 f0)) (mul (mul f3 f1) f0)) (mul (scale 3 (mul f2 f2)) f0))
    (mul (scale 3 f2) (mul f1 f1))

def ddN3I (U : IntervalRat) : IntervalRat :=
  let f0 := fI 0 U; let f1 := fI 1 U; let f2 := fI 2 U; let f3 := fI 3 U; let f4 := fI 4 U
  let f5 := fI 5 U
  add (add (sub (add (mul f5 (mul f0 f0)) (mul (mul f4 f1) f0)) (mul (scale 7 (mul f3 f2)) f0))
    (mul (scale 2 f3) (mul f1 f1))) (mul (scale 3 (mul f2 f2)) f1)

lemma encl_N3 : Encl N3 N3I := by
  intro u U hu hu0
  have e := fun k => encl_f k u U hu hu0
  have h := mem_add (mem_sub (mem_mul (e 3) (mem_mul (e 0) (e 0)))
    (mem_mul (mem_scale 3 (mem_mul (e 2) (e 1))) (e 0)))
    (mem_scale 2 (mem_mul (e 1) (mem_mul (e 1) (e 1))))
  unfold N3; convert h using 1 <;> first | rfl | (push_cast; ring)

lemma encl_dN3 : Encl dN3 dN3I := by
  intro u U hu hu0
  have e := fun k => encl_f k u U hu hu0
  have h := mem_add (mem_sub (mem_sub (mem_mul (e 4) (mem_mul (e 0) (e 0)))
    (mem_mul (mem_mul (e 3) (e 1)) (e 0))) (mem_mul (mem_scale 3 (mem_mul (e 2) (e 2))) (e 0)))
    (mem_mul (mem_scale 3 (e 2)) (mem_mul (e 1) (e 1)))
  unfold dN3; convert h using 1 <;> first | rfl | (push_cast; ring)

lemma encl_ddN3 : Encl ddN3 ddN3I := by
  intro u U hu hu0
  have e := fun k => encl_f k u U hu hu0
  have h := mem_add (mem_add (mem_sub (mem_add (mem_mul (e 5) (mem_mul (e 0) (e 0)))
    (mem_mul (mem_mul (e 4) (e 1)) (e 0))) (mem_mul (mem_scale 7 (mem_mul (e 3) (e 2))) (e 0)))
    (mem_mul (mem_scale 2 (e 3)) (mem_mul (e 1) (e 1)))) (mem_mul (mem_scale 3 (mem_mul (e 2) (e 2))) (e 1))
  unfold ddN3; convert h using 1 <;> first | rfl | (push_cast; ring)

end XiTuran
