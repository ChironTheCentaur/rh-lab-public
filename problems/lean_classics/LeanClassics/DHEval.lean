import LeanClassics.DHEvalCore
import LeanClassics.DHLEM
import LeanClassics.DHGauss

/-!
# A certified evaluator for the Davenport–Heilbronn function

`dhBox tab logF σ t M` is a complex rectangle computed in rational interval arithmetic from

    dh s = ∑_{n < 5M} κ(n) n^(−s) + ∑_{j=1}^{4} κ(j) · shTail s j M,     κ(n) = c χ(n) + c̄ χ⁻¹(n),

(`dh_eq_LEM` expanded), with `c = conj w` boxed by `DHGauss`'s `w_re_enclosure` / `w_im_enclosure`, `n^(−s)` by
`cpowL`, and each `shRem/120` replaced by the box `[−r, r]²` with `r` from `norm_shRem_le`, where
`|s + i| ≤ |σ + i| + |t|` and `(5M+j)^(−(σ+4)) = exp(−(σ+4) log(5M+j))` is bounded above by an `expL` enclosure.
The character table `tab` and the log enclosure `logF` are parameters so that planted controls can corrupt them.
-/

open Complex
open LeanCert.Core LeanCert.Core.IntervalRat
open LeanClassics.DavenportHeilbronn.EM

namespace LeanClassics.DavenportHeilbronn.Eval

/-- `χ` mod 5 on a natural, by residue: `0, 1, i, −i, −1`. -/
def chiTab (n : ℕ) : ℚ × ℚ :=
  match n % 5 with
  | 1 => (1, 0)
  | 2 => (0, 1)
  | 3 => (0, -1)
  | 4 => (-1, 0)
  | _ => (0, 0)

/-- `w.re` and `w.im` to `2⁻⁶⁰` (`w_re_enclosure`, `w_im_enclosure`). -/
def wRe : IntervalRat :=
  ⟨(17744630700724377444 - 16) / 18446744073709551616, (17744630700724377444 + 16) / 18446744073709551616,
    by norm_num⟩

def wIm : IntervalRat :=
  ⟨(5040877722763006380 - 16) / 18446744073709551616, (5040877722763006380 + 16) / 18446744073709551616,
    by norm_num⟩

/-- `conj c = w`. -/
def wBox : CI := ⟨wRe, wIm⟩

/-- `c = conj w`. -/
def cBox : CI := ⟨wRe, neg wIm⟩

/-- `κ(n) = c χ(n) + c̄ χ⁻¹(n)` (for a unit value, `χ⁻¹(n) = conj χ(n)`). -/
def kBox (tab : ℕ → ℚ × ℚ) (n : ℕ) : CI :=
  cadd (cmul cBox (cpt (tab n).1 (tab n).2)) (cmul wBox (cpt (tab n).1 (-(tab n).2)))

/-- `κ(n) n^(−s)`, and `0` on multiples of 5. -/
def termBox (tab : ℕ → ℚ × ℚ) (logF : ℕ → IntervalRat) (σ t : ℚ) (n : ℕ) : CI :=
  if n % 5 = 0 then cpt 0 0 else cmul (kBox tab n) (cpowL (logF n) (-σ) (-t))

/-- `∑_{n < k} κ(n) n^(−s)`. -/
def finBox (tab : ℕ → ℚ × ℚ) (logF : ℕ → IntervalRat) (σ t : ℚ) : ℕ → CI
  | 0 => cpt 0 0
  | k + 1 => cadd (finBox tab logF σ t k) (termBox tab logF σ t k)

/-- Exact product of rational complex numbers. -/
def cmulQ (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- `1 / (5(s − 1))` exactly. -/
def poleInv (σ t : ℚ) : ℚ × ℚ :=
  let D := 25 * ((σ - 1) * (σ - 1) + t * t)
  (5 * (σ - 1) / D, -(5 * t) / D)

/-- `shCoeff s 3 = −125 s(s+1)(s+2)` exactly. -/
def c3 (σ t : ℚ) : ℚ × ℚ :=
  let p := cmulQ (cmulQ (σ, t) (σ + 1, t)) (σ + 2, t)
  (-125 * p.1, -125 * p.2)

/-- Radius for `shRem/120` from `norm_shRem_le`. -/
def remRad (σ t : ℚ) (L : IntervalRat) : ℚ :=
  1 / 120 * (7 / 96 * (3125 * ((|σ| + |t|) * (|σ + 1| + |t|) * (|σ + 2| + |t|) * (|σ + 3| + |t|) * (|σ + 4| + |t|)))
    * ((expL L (-(σ + 4))).hi / (5 * (σ + 4))))

/-- `shTail s j M` with `b = 5M + j`. -/
def tailBox (logF : ℕ → IntervalRat) (σ t : ℚ) (M j : ℕ) : CI :=
  let L := logF (5 * M + j)
  let P := cmul (cpowL L (1 - σ) (-t)) (cpt (poleInv σ t).1 (poleInv σ t).2)
  let F0 := cpowL L (-σ) (-t)
  let F1 := cmul (cpt (-5 * σ) (-5 * t)) (cpowL L (-σ - 1) (-t))
  let F3 := cmul (cpt (c3 σ t).1 (c3 σ t).2) (cpowL L (-σ - 3) (-t))
  cadd (cadd (csub (cadd P (cmul F0 (cpt (1 / 2) 0))) (cmul F1 (cpt (1 / 12) 0))) (cmul F3 (cpt (1 / 720) 0)))
    (cbox (remRad σ t L))

/-- The enclosure of `dh (σ + t i)`. -/
def dhBox (tab : ℕ → ℚ × ℚ) (logF : ℕ → IntervalRat) (σ t : ℚ) (M : ℕ) : CI :=
  cadd (finBox tab logF σ t (5 * M))
    (cadd (cadd (cadd (cmul (kBox tab 1) (tailBox logF σ t M 1)) (cmul (kBox tab 2) (tailBox logF σ t M 2)))
      (cmul (kBox tab 3) (tailBox logF σ t M 3))) (cmul (kBox tab 4) (tailBox logF σ t M 4)))

/-- Rational upper bound for the norm of any point of a box. -/
def normUp (B : CI) : ℚ := max |B.re.lo| |B.re.hi| + max |B.im.lo| |B.im.hi|

/-- Lower bound for `|x|` on an interval. -/
def absLo (I : IntervalRat) : ℚ := if 0 < I.lo then I.lo else if I.hi < 0 then -I.hi else 0

/-- Rational lower bound for the norm of any point of a box. -/
def normLo (B : CI) : ℚ := max (absLo B.re) (absLo B.im)

/-! ## Soundness -/

/-- The table is `χ`. -/
lemma chi_natCast (n : ℕ) : chi (n : ZMod 5) = ((chiTab n).1 : ℂ) + ((chiTab n).2 : ℂ) * I := by
  rw [← ZMod.natCast_mod n 5]
  unfold chiTab
  have hlt : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  generalize n % 5 = r at hlt ⊢
  interval_cases r
  · rw [show chi ((0 : ℕ) : ZMod 5) = 0 from rfl]; simp
  · rw [show chi ((1 : ℕ) : ZMod 5) = 1 from rfl]; simp
  · rw [show chi ((2 : ℕ) : ZMod 5) = I from rfl]; simp
  · rw [show chi ((3 : ℕ) : ZMod 5) = -I from rfl]; simp
  · rw [show chi ((4 : ℕ) : ZMod 5) = -1 from rfl]; simp

/-- `χ⁻¹ = χ̄` on the table. -/
lemma chiInv_natCast (n : ℕ) :
    chi⁻¹ (n : ZMod 5) = ((chiTab n).1 : ℂ) + ((-(chiTab n).2 : ℚ) : ℂ) * I := by
  rw [MulChar.inv_apply_eq_inv', chi_natCast]
  unfold chiTab
  have hlt : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  generalize n % 5 = r at hlt ⊢
  interval_cases r <;> simp

/-- `κ(n) = c χ(n) + c̄ χ⁻¹(n)`, the coefficient of `n^(−s)` in `dh`. -/
noncomputable def kappa (n : ℕ) : ℂ := c * chi (n : ZMod 5) + (starRingEnd ℂ) c * chi⁻¹ (n : ZMod 5)

lemma mem_wRe : w.re ∈ wRe := by
  have h := abs_le.1 w_re_enclosure
  rw [mem_def]; simp only [wRe]; push_cast
  constructor <;> linarith [h.1, h.2]

lemma mem_wIm : w.im ∈ wIm := by
  have h := abs_le.1 w_im_enclosure
  rw [mem_def]; simp only [wIm]; push_cast
  constructor <;> linarith [h.1, h.2]

lemma mem_cBox : CI.Mem c cBox :=
  ⟨by rw [c, Complex.conj_re]; exact mem_wRe, by rw [c, Complex.conj_im]; exact mem_neg mem_wIm⟩

lemma mem_wBox : CI.Mem ((starRingEnd ℂ) c) wBox := by
  rw [c, Complex.conj_conj]; exact ⟨mem_wRe, mem_wIm⟩

lemma mem_kBox (n : ℕ) : CI.Mem (kappa n) (kBox chiTab n) := by
  unfold kappa kBox
  rw [chi_natCast, chiInv_natCast]
  exact mem_cadd (mem_cmul mem_cBox (mem_cpt _ _)) (mem_cmul mem_wBox (mem_cpt _ _))

lemma kappa_of_mod_eq_zero {n : ℕ} (h : n % 5 = 0) : kappa n = 0 := by
  have h0 : chi (n : ZMod 5) = 0 := by rw [chi_natCast]; simp [chiTab, h]
  have h1 : chi⁻¹ (n : ZMod 5) = 0 := by rw [chiInv_natCast]; simp [chiTab, h]
  rw [kappa, h0, h1]; ring

lemma natCast_cpow_eq (n : ℕ) (σ t : ℚ) :
    (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) = (((n : ℝ)) : ℂ) ^ (((-σ : ℚ) : ℂ) + ((-t : ℚ) : ℂ) * I) := by
  push_cast; ring_nf

lemma mem_termBox (σ t : ℚ) (n : ℕ) :
    CI.Mem (kappa n * (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))) (termBox chiTab logN σ t n) := by
  unfold termBox
  split_ifs with h
  · rw [kappa_of_mod_eq_zero h, zero_mul]
    simpa using mem_cpt 0 0
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (fun h0 => h (by simp [h0]))
    rw [natCast_cpow_eq]
    exact mem_cmul (mem_kBox n) (mem_cpowL (by exact_mod_cast hn) (mem_logN hn) _ _)

lemma mem_finBox (σ t : ℚ) (k : ℕ) :
    CI.Mem (∑ n ∈ Finset.range k, kappa n * (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))) (finBox chiTab logN σ t k) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, finBox]
    simpa using mem_cpt 0 0
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact mem_cadd ih (mem_termBox σ t k)

/-! ### The tail -/

lemma poleInv_spec {σ t : ℚ} (hs1 : (σ : ℂ) + (t : ℂ) * I ≠ 1) :
    1 / (5 * ((σ : ℂ) + (t : ℂ) * I - 1)) = ((poleInv σ t).1 : ℂ) + ((poleInv σ t).2 : ℂ) * I := by
  have hne : ((σ : ℝ) - 1) * ((σ : ℝ) - 1) + (t : ℝ) * (t : ℝ) ≠ 0 := by
    intro h0
    have h1 : (σ : ℝ) - 1 = 0 := by nlinarith [mul_self_nonneg ((σ : ℝ) - 1), mul_self_nonneg (t : ℝ)]
    have h2 : (t : ℝ) = 0 := by nlinarith [mul_self_nonneg ((σ : ℝ) - 1), mul_self_nonneg (t : ℝ)]
    have hσ1 : σ = 1 := by exact_mod_cast (show (σ : ℝ) = 1 by linarith)
    have ht0 : t = 0 := by exact_mod_cast h2
    exact hs1 (by rw [hσ1, ht0]; push_cast; ring)
  have hp : (((poleInv σ t).1 : ℚ) : ℝ)
      = 5 * ((σ : ℝ) - 1) / (25 * (((σ : ℝ) - 1) * ((σ : ℝ) - 1) + (t : ℝ) * (t : ℝ))) := by
    simp only [poleInv]; push_cast; ring
  have hq : (((poleInv σ t).2 : ℚ) : ℝ)
      = -(5 * (t : ℝ)) / (25 * (((σ : ℝ) - 1) * ((σ : ℝ) - 1) + (t : ℝ) * (t : ℝ))) := by
    simp only [poleInv]; push_cast; ring
  generalize (poleInv σ t).1 = p at hp ⊢
  generalize (poleInv σ t).2 = q at hq ⊢
  have hz : 5 * ((σ : ℂ) + (t : ℂ) * I - 1) ≠ 0 := by
    intro h0; apply hs1; linear_combination h0 / 5
  have hne2 : (1 - (σ : ℝ) * 2 + (σ : ℝ) ^ 2 + (t : ℝ) ^ 2) ≠ 0 := by
    intro h0; apply hne; linear_combination h0
  rw [one_div, inv_eq_iff_eq_inv, eq_comm, inv_eq_of_mul_eq_one_right]
  apply Complex.ext <;> simp <;> rw [hp, hq] <;> field_simp <;> ring_nf <;> field_simp [hne2] <;> ring

lemma c3_spec (σ t : ℚ) :
    shCoeff ((σ : ℂ) + (t : ℂ) * I) 3 = ((c3 σ t).1 : ℂ) + ((c3 σ t).2 : ℂ) * I := by
  rw [shCoeff_three]
  apply Complex.ext <;> simp [c3, cmulQ] <;> ring

lemma rpow_le_expL_hi {b : ℝ} (hb : 0 < b) {L : IntervalRat} (hL : Real.log b ∈ L) (u : ℚ) :
    b ^ (u : ℝ) ≤ ((expL L u).hi : ℝ) := by
  rw [Real.rpow_def_of_pos hb, mul_comm]
  exact ((mem_def _ _).1 (mem_expL hL u)).2

lemma norm_add_nat_le (s : ℂ) (k : ℕ) : ‖s + k‖ ≤ |s.re + k| + |s.im| := by
  have h := Complex.norm_le_abs_re_add_abs_im (s + k)
  simpa using h

lemma norm_shRem_div_le {σ t : ℚ} (hσ : -4 < σ) {M j : ℕ} (hM : 1 ≤ M) :
    ‖shRem ((σ : ℂ) + (t : ℂ) * I) (j : ℝ) M / 120‖ ≤ (remRad σ t (logN (5 * M + j)) : ℝ) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I with hsdef
  have hre : s.re = σ := by simp [hsdef]
  have him : s.im = t := by simp [hsdef]
  have hσ' : -4 < s.re := by rw [hre]; exact_mod_cast hσ
  have hb : (0 : ℝ) < ((5 * M + j : ℕ) : ℝ) := by
    have : 1 ≤ 5 * M + j := by omega
    exact_mod_cast this
  have hL := mem_logN (n := 5 * M + j) (by omega)
  have hrem := norm_shRem_le hσ' (a := (j : ℝ)) (Nat.cast_nonneg j) hM
  have hpow : (5 * (M : ℝ) + j) ^ (-(s.re + 4)) ≤ ((expL (logN (5 * M + j)) (-(σ + 4))).hi : ℝ) := by
    have h := rpow_le_expL_hi hb hL (-(σ + 4))
    push_cast at h ⊢
    rw [hre]; exact h
  have hn : ∀ k : ℕ, ‖s + k‖ ≤ |(σ : ℝ) + k| + |(t : ℝ)| := by
    intro k; have := norm_add_nat_le s k; rwa [hre, him] at this
  have h0 := hn 0
  have h1 := hn 1
  have h2 := hn 2
  have h3 := hn 3
  have h4 := hn 4
  simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2 h3 h4
  have h4' : (0 : ℝ) < s.re + 4 := by linarith
  rw [norm_div, show ‖(120 : ℂ)‖ = 120 by norm_num]
  unfold remRad
  push_cast
  rw [hre] at hrem h4'
  have hden : (0 : ℝ) < 5 * ((σ : ℝ) + 4) := by linarith
  calc ‖shRem s (j : ℝ) M‖ / 120
      ≤ (7 / 96 * (3125 * (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖))
          * ((5 * M + j) ^ (-((σ : ℝ) + 4)) / (5 * ((σ : ℝ) + 4)))) / 120 := by gcongr
    _ ≤ 1 / 120 * (7 / 96 * (3125 * ((|(σ : ℝ)| + |(t : ℝ)|) * (|(σ : ℝ) + 1| + |(t : ℝ)|)
          * (|(σ : ℝ) + 2| + |(t : ℝ)|) * (|(σ : ℝ) + 3| + |(t : ℝ)|) * (|(σ : ℝ) + 4| + |(t : ℝ)|)))
          * (((expL (logN (5 * M + j)) (-(σ + 4))).hi : ℝ) / (5 * ((σ : ℝ) + 4)))) := by
        rw [div_eq_mul_one_div _ (120 : ℝ), mul_comm _ (1 / 120 : ℝ)]
        gcongr
        · have := hpow; rw [hre] at this; exact this

/-- The explicit part of `shTail`: everything but `shRem/120`. -/
noncomputable def shMain (s : ℂ) (a : ℝ) (M : ℕ) : ℂ :=
  ((5 * M + a : ℝ) : ℂ) ^ (1 - s) / (5 * (s - 1)) + shF s a 0 M / 2 - shF s a 1 M / 12 + shF s a 3 M / 720

lemma shTail_sub_shMain (s : ℂ) (a : ℝ) (M : ℕ) : shTail s a M - shMain s a M = shRem s a M / 120 := by
  simp only [shTail, shMain]; ring

/-- **Part A: the tail corollary with a rational bound.** For rational `s = σ + t i` with `−4 < σ`, `M ≥ 1`:
`‖shTail s j M − shMain s j M‖ ≤ remRad σ t (logN (5M + j))`, a rational number; it is `norm_shRem_le / 120` with
`|s + i| ≤ |σ + i| + |t|` and `(5M+j)^(−(σ+4)) ≤ (expL (logN (5M+j)) (−(σ+4))).hi`. -/
theorem norm_shTail_sub_main_le {σ t : ℚ} (hσ : -4 < σ) {M j : ℕ} (hM : 1 ≤ M) :
    ‖shTail ((σ : ℂ) + (t : ℂ) * I) (j : ℝ) M - shMain ((σ : ℂ) + (t : ℂ) * I) (j : ℝ) M‖
      ≤ (remRad σ t (logN (5 * M + j)) : ℝ) := by
  rw [shTail_sub_shMain]
  exact norm_shRem_div_le hσ hM

lemma mem_tailBox {σ t : ℚ} (hσ : -4 < σ) (hs1 : (σ : ℂ) + (t : ℂ) * I ≠ 1) {M : ℕ} (hM : 1 ≤ M) (j : ℕ) :
    CI.Mem (shTail ((σ : ℂ) + (t : ℂ) * I) (j : ℝ) M) (tailBox logN σ t M j) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I with hsdef
  have hb : (0 : ℝ) < ((5 * M + j : ℕ) : ℝ) := by
    have : 1 ≤ 5 * M + j := by omega
    exact_mod_cast this
  have hL := mem_logN (n := 5 * M + j) (by omega)
  have hbase : (((5 * M + j : ℕ) : ℝ) : ℂ) = ((5 * (M : ℝ) + (j : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have hcp : ∀ u v : ℚ, CI.Mem (((5 * (M : ℝ) + (j : ℝ) : ℝ) : ℂ) ^ ((u : ℂ) + (v : ℂ) * I))
      (cpowL (logN (5 * M + j)) u v) := by
    intro u v; rw [← hbase]; exact mem_cpowL hb hL u v
  have eP : ((5 * (M : ℝ) + (j : ℝ) : ℝ) : ℂ) ^ (1 - s) / (5 * (s - 1))
      = ((5 * (M : ℝ) + (j : ℝ) : ℝ) : ℂ) ^ (((1 - σ : ℚ) : ℂ) + ((-t : ℚ) : ℂ) * I)
        * (((poleInv σ t).1 : ℂ) + ((poleInv σ t).2 : ℂ) * I) := by
    rw [← poleInv_spec hs1, hsdef]; push_cast; ring_nf
  have e0 : shF s (j : ℝ) 0 M / 2 = ((5 * (M : ℝ) + (j : ℝ) : ℝ) : ℂ) ^ (((-σ : ℚ) : ℂ) + ((-t : ℚ) : ℂ) * I)
      * (((1 / 2 : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * I) := by
    simp only [shF, shCoeff, hsdef]; push_cast; ring_nf
  have e1 : shF s (j : ℝ) 1 M / 12 = ((((-5 * σ : ℚ) : ℂ) + ((-5 * t : ℚ) : ℂ) * I)
      * ((5 * (M : ℝ) + (j : ℝ) : ℝ) : ℂ) ^ (((-σ - 1 : ℚ) : ℂ) + ((-t : ℚ) : ℂ) * I))
      * (((1 / 12 : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * I) := by
    simp only [shF, shCoeff_one, hsdef]; push_cast; ring_nf
  have e3 : shF s (j : ℝ) 3 M / 720 = ((((c3 σ t).1 : ℂ) + ((c3 σ t).2 : ℂ) * I)
      * ((5 * (M : ℝ) + (j : ℝ) : ℝ) : ℂ) ^ (((-σ - 3 : ℚ) : ℂ) + ((-t : ℚ) : ℂ) * I))
      * (((1 / 720 : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * I) := by
    rw [shF, c3_spec, hsdef]; push_cast; ring_nf
  have hR : CI.Mem (shRem s (j : ℝ) M / 120) (cbox (remRad σ t (logN (5 * M + j)))) :=
    mem_cbox (norm_shRem_div_le hσ hM)
  have hT : shTail s (j : ℝ) M
      = ((5 * (M : ℝ) + (j : ℝ) : ℝ) : ℂ) ^ (1 - s) / (5 * (s - 1)) + shF s (j : ℝ) 0 M / 2
        - shF s (j : ℝ) 1 M / 12 + shF s (j : ℝ) 3 M / 720 + shRem s (j : ℝ) M / 120 := rfl
  rw [hT, eP, e0, e1, e3]
  exact mem_cadd (mem_cadd (mem_csub (mem_cadd (mem_cmul (hcp _ _) (mem_cpt _ _))
    (mem_cmul (hcp _ _) (mem_cpt _ _))) (mem_cmul (mem_cmul (mem_cpt _ _) (hcp _ _)) (mem_cpt _ _)))
    (mem_cmul (mem_cmul (mem_cpt _ _) (hcp _ _)) (mem_cpt _ _))) hR

/-! ### `dh` expanded -/

lemma dh_decomp {σ t : ℚ} (hσ : -4 < σ) (hs1 : (σ : ℂ) + (t : ℂ) * I ≠ 1) {M : ℕ} (hM : 1 ≤ M) :
    dh ((σ : ℂ) + (t : ℂ) * I)
      = (∑ n ∈ Finset.range (5 * M), kappa n * (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)))
        + (kappa 1 * shTail ((σ : ℂ) + (t : ℂ) * I) ((1 : ℕ) : ℝ) M
          + kappa 2 * shTail ((σ : ℂ) + (t : ℂ) * I) ((2 : ℕ) : ℝ) M
          + kappa 3 * shTail ((σ : ℂ) + (t : ℂ) * I) ((3 : ℕ) : ℝ) M
          + kappa 4 * shTail ((σ : ℂ) + (t : ℂ) * I) ((4 : ℕ) : ℝ) M) := by
  have hre : -4 < ((σ : ℂ) + (t : ℂ) * I).re := by simp; exact_mod_cast hσ
  have hsum : ∀ f : ZMod 5 → ℂ, ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 := fun f => Fin.sum_univ_five f
  rw [dh_eq_LEM hM hre hs1, LEM, LEM, lemFinite, lemFinite, hsum, hsum]
  have hk : ∑ n ∈ Finset.range (5 * M), kappa n * (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))
      = c * ∑ n ∈ Finset.range (5 * M), chi n * (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))
        + (starRingEnd ℂ) c * ∑ n ∈ Finset.range (5 * M), chi⁻¹ n * (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n _; simp only [kappa]; ring
  rw [hk]
  have z0 : chi (0 : ZMod 5) = 0 := rfl
  have z0' : chi⁻¹ (0 : ZMod 5) = 0 := by rw [MulChar.inv_apply_eq_inv', z0, inv_zero]
  have v1 : (1 : ZMod 5).val = 1 := rfl
  have v2 : (2 : ZMod 5).val = 2 := rfl
  have v3 : (3 : ZMod 5).val = 3 := rfl
  have v4 : (4 : ZMod 5).val = 4 := rfl
  rw [z0, z0', v1, v2, v3, v4]
  simp only [kappa, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- **Soundness of the evaluator:** `dh (σ + t i) ∈ dhBox chiTab logN σ t M` for `−4 < σ`, `σ + t i ≠ 1`, `1 ≤ M`. -/
theorem mem_dhBox {σ t : ℚ} (hσ : -4 < σ) (hs1 : (σ : ℂ) + (t : ℂ) * I ≠ 1) {M : ℕ} (hM : 1 ≤ M) :
    CI.Mem (dh ((σ : ℂ) + (t : ℂ) * I)) (dhBox chiTab logN σ t M) := by
  rw [dh_decomp hσ hs1 hM]
  exact mem_cadd (mem_finBox σ t (5 * M))
    (mem_cadd (mem_cadd (mem_cadd (mem_cmul (mem_kBox 1) (mem_tailBox hσ hs1 hM 1))
      (mem_cmul (mem_kBox 2) (mem_tailBox hσ hs1 hM 2))) (mem_cmul (mem_kBox 3) (mem_tailBox hσ hs1 hM 3)))
      (mem_cmul (mem_kBox 4) (mem_tailBox hσ hs1 hM 4)))

/-! ### Norm bounds from a box -/

lemma norm_le_normUp {z : ℂ} {B : CI} (h : CI.Mem z B) : ‖z‖ ≤ (normUp B : ℝ) := by
  have hre := (mem_def _ _).1 h.1
  have him := (mem_def _ _).1 h.2
  have a1 : |z.re| ≤ max |(B.re.lo : ℝ)| |(B.re.hi : ℝ)| := abs_le_max_abs_abs hre.1 hre.2
  have a2 : |z.im| ≤ max |(B.im.lo : ℝ)| |(B.im.hi : ℝ)| := abs_le_max_abs_abs him.1 him.2
  unfold normUp; push_cast
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add a1 a2)

lemma absLo_le {x : ℝ} {I : IntervalRat} (h : x ∈ I) : (absLo I : ℝ) ≤ |x| := by
  have hx := (mem_def _ _).1 h
  unfold absLo
  split_ifs with h1 h2
  · have : (0 : ℝ) < I.lo := by exact_mod_cast h1
    rw [abs_of_pos (by linarith)]; exact hx.1
  · have : (I.hi : ℝ) < 0 := by exact_mod_cast h2
    rw [abs_of_neg (by linarith)]; push_cast; linarith [hx.2]
  · simp

lemma normLo_le {z : ℂ} {B : CI} (h : CI.Mem z B) : (normLo B : ℝ) ≤ ‖z‖ := by
  unfold normLo; push_cast
  exact max_le ((absLo_le h.1).trans (Complex.abs_re_le_norm z)) ((absLo_le h.2).trans (Complex.abs_im_le_norm z))

/-! ## Certificates with hints

The kernel reduces call-by-name, so a nested sum of boxes re-evaluates shared subterms, and one `decide +kernel` over
many terms grows superlinearly (measured: 20 terms 63 s, 40 terms 358 s). A certificate instead carries a claimed box for
every term (`claims n`, a plain `ℚ⁴`); the terms are checked against their claims in chunks of 5, one small
`decide +kernel` theorem per chunk (`chunkOK`, combined by `terms_of_chunks`), and the sums run over the claims by four
linear recursions inside one final `Bool` (`certUp` / `certLo`). Soundness does not depend on the claims. -/

/-- A box given by `(re.lo, re.hi, im.lo, im.hi)`. -/
abbrev QBox := ℚ × ℚ × ℚ × ℚ

/-- Claims are stored as integer numerators over `2^56` (every rounded endpoint is such a multiple). -/
def qOfInt (x : ℤ × ℤ × ℤ × ℤ) : QBox :=
  ((x.1 : ℚ) / 72057594037927936, (x.2.1 : ℚ) / 72057594037927936, (x.2.2.1 : ℚ) / 72057594037927936,
    (x.2.2.2 : ℚ) / 72057594037927936)

/-- `A ⊆ q`. -/
def cle (A : CI) (q : QBox) : Bool :=
  decide (q.1 ≤ A.re.lo) && decide (A.re.hi ≤ q.2.1) && decide (q.2.2.1 ≤ A.im.lo) && decide (A.im.hi ≤ q.2.2.2)

/-- `z ∈ q`. -/
def QBox.Mem (z : ℂ) (q : QBox) : Prop :=
  (q.1 : ℝ) ≤ z.re ∧ z.re ≤ q.2.1 ∧ (q.2.2.1 : ℝ) ≤ z.im ∧ z.im ≤ q.2.2.2

lemma QBox.mem_of_cle {z : ℂ} {A : CI} {q : QBox} (hz : CI.Mem z A) (h : cle A q = true) : QBox.Mem z q := by
  simp only [cle, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hr := (mem_def _ _).1 hz.1
  have hi := (mem_def _ _).1 hz.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast h1) hr.1
  · exact le_trans hr.2 (by exact_mod_cast h2)
  · exact le_trans (by exact_mod_cast h3) hi.1
  · exact le_trans hi.2 (by exact_mod_cast h4)

def sumReLo (f : ℕ → QBox) : ℕ → ℚ
  | 0 => 0
  | k + 1 => sumReLo f k + (f k).1

def sumReHi (f : ℕ → QBox) : ℕ → ℚ
  | 0 => 0
  | k + 1 => sumReHi f k + (f k).2.1

def sumImLo (f : ℕ → QBox) : ℕ → ℚ
  | 0 => 0
  | k + 1 => sumImLo f k + (f k).2.2.1

def sumImHi (f : ℕ → QBox) : ℕ → ℚ
  | 0 => 0
  | k + 1 => sumImHi f k + (f k).2.2.2

lemma mem_sumBox {f : ℕ → QBox} {z : ℕ → ℂ} (k : ℕ) (h : ∀ n < k, QBox.Mem (z n) (f n)) :
    QBox.Mem (∑ n ∈ Finset.range k, z n) (sumReLo f k, sumReHi f k, sumImLo f k, sumImHi f k) := by
  induction k with
  | zero => simp [QBox.Mem, sumReLo, sumReHi, sumImLo, sumImHi]
  | succ k ih =>
    have ih' := ih (fun n hn => h n (by omega))
    have hk := h k (by omega)
    obtain ⟨a1, a2, a3, a4⟩ := ih'
    obtain ⟨b1, b2, b3, b4⟩ := hk
    simp only [QBox.Mem, Finset.sum_range_succ, Complex.add_re, Complex.add_im, sumReLo, sumReHi, sumImLo,
      sumImHi, Rat.cast_add] at *
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The total box: the finite-sum claims plus the four tail claims. -/
def totalBox (claims tclaims : ℕ → QBox) (M : ℕ) : QBox :=
  (sumReLo claims (5 * M) + (tclaims 1).1 + (tclaims 2).1 + (tclaims 3).1 + (tclaims 4).1,
   sumReHi claims (5 * M) + (tclaims 1).2.1 + (tclaims 2).2.1 + (tclaims 3).2.1 + (tclaims 4).2.1,
   sumImLo claims (5 * M) + (tclaims 1).2.2.1 + (tclaims 2).2.2.1 + (tclaims 3).2.2.1 + (tclaims 4).2.2.1,
   sumImHi claims (5 * M) + (tclaims 1).2.2.2 + (tclaims 2).2.2.2 + (tclaims 3).2.2.2 + (tclaims 4).2.2.2)

/-- The terms `a, …, a + len − 1` inside their claims. -/
def chunkOK (tab : ℕ → ℚ × ℚ) (logF : ℕ → IntervalRat) (σ t : ℚ) (claims : ℕ → QBox) (a : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => chunkOK tab logF σ t claims a k && cle (termBox tab logF σ t (a + k)) (claims (a + k))

/-- The four tail terms inside their claims. -/
def tailsOK (tab : ℕ → ℚ × ℚ) (logF : ℕ → IntervalRat) (σ t : ℚ) (M : ℕ) (tclaims : ℕ → QBox) : Bool :=
  cle (cmul (kBox tab 1) (tailBox logF σ t M 1)) (tclaims 1) &&
  cle (cmul (kBox tab 2) (tailBox logF σ t M 2)) (tclaims 2) &&
  cle (cmul (kBox tab 3) (tailBox logF σ t M 3)) (tclaims 3) &&
  cle (cmul (kBox tab 4) (tailBox logF σ t M 4)) (tclaims 4)

/-- The side conditions of `mem_dhBox`, as a `Bool`. -/
def sideOK (σ t : ℚ) (M : ℕ) : Bool := decide (1 ≤ M) && decide (-4 < σ) && decide (t ≠ 0)

lemma chunkOK_spec {tab : ℕ → ℚ × ℚ} {logF : ℕ → IntervalRat} {σ t : ℚ} {claims : ℕ → QBox} {a : ℕ} :
    ∀ len, chunkOK tab logF σ t claims a len = true → ∀ k < len, cle (termBox tab logF σ t (a + k)) (claims (a + k)) = true
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | len + 1, h, k, hk => by
    simp only [chunkOK, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact chunkOK_spec len h.1 k hk
    · exact h.2

/-- Chunks of 5 cover `0, …, 5M − 1`. -/
lemma terms_of_chunks {tab : ℕ → ℚ × ℚ} {logF : ℕ → IntervalRat} {σ t : ℚ} {claims : ℕ → QBox} {M : ℕ}
    (h : ∀ i < M, chunkOK tab logF σ t claims (5 * i) 5 = true) :
    ∀ n < 5 * M, cle (termBox tab logF σ t n) (claims n) = true := by
  intro n hn
  have := chunkOK_spec 5 (h (n / 5) (by omega)) (n % 5) (Nat.mod_lt _ (by norm_num))
  rwa [Nat.div_add_mod] at this

/-- **Soundness of a hinted certificate:** if the side conditions, every term check and the tail checks pass (with
the true table `chiTab` and `logN`), then `dh (σ + t i)` lies in `totalBox claims tclaims M`. -/
theorem mem_totalBox {σ t : ℚ} {M : ℕ} {claims tclaims : ℕ → QBox}
    (hside : sideOK σ t M = true) (hterms : ∀ n < 5 * M, cle (termBox chiTab logN σ t n) (claims n) = true)
    (htails : tailsOK chiTab logN σ t M tclaims = true) :
    QBox.Mem (dh ((σ : ℂ) + (t : ℂ) * I)) (totalBox claims tclaims M) := by
  simp only [sideOK, Bool.and_eq_true, decide_eq_true_eq] at hside
  obtain ⟨⟨hM, hσ⟩, ht⟩ := hside
  have hs1 : (σ : ℂ) + (t : ℂ) * I ≠ 1 := by
    intro h; apply ht
    have := congrArg Complex.im h; simpa using this
  simp only [tailsOK, Bool.and_eq_true] at htails
  obtain ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩ := htails
  have hfin := mem_sumBox (f := claims) (5 * M) (fun n hn =>
    QBox.mem_of_cle (mem_termBox σ t n) (hterms n hn))
  have q1 := QBox.mem_of_cle (mem_cmul (mem_kBox 1) (mem_tailBox hσ hs1 hM 1)) t1
  have q2 := QBox.mem_of_cle (mem_cmul (mem_kBox 2) (mem_tailBox hσ hs1 hM 2)) t2
  have q3 := QBox.mem_of_cle (mem_cmul (mem_kBox 3) (mem_tailBox hσ hs1 hM 3)) t3
  have q4 := QBox.mem_of_cle (mem_cmul (mem_kBox 4) (mem_tailBox hσ hs1 hM 4)) t4
  rw [dh_decomp hσ hs1 hM]
  obtain ⟨a1, a2, a3, a4⟩ := hfin
  obtain ⟨b1, b2, b3, b4⟩ := q1
  obtain ⟨c1, c2, c3, c4⟩ := q2
  obtain ⟨d1, d2, d3, d4⟩ := q3
  obtain ⟨e1, e2, e3, e4⟩ := q4
  simp only [QBox.Mem, totalBox, Complex.add_re, Complex.add_im, Rat.cast_add] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Norm bounds from a `QBox`. -/
def qNormUp (q : QBox) : ℚ := max |q.1| |q.2.1| + max |q.2.2.1| |q.2.2.2|

def qNormLo (q : QBox) : ℚ :=
  max (if 0 < q.1 then q.1 else if q.2.1 < 0 then -q.2.1 else 0)
      (if 0 < q.2.2.1 then q.2.2.1 else if q.2.2.2 < 0 then -q.2.2.2 else 0)

lemma norm_le_qNormUp {z : ℂ} {q : QBox} (h : QBox.Mem z q) : ‖z‖ ≤ (qNormUp q : ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have a1 : |z.re| ≤ max |(q.1 : ℝ)| |(q.2.1 : ℝ)| := abs_le_max_abs_abs h1 h2
  have a2 : |z.im| ≤ max |(q.2.2.1 : ℝ)| |(q.2.2.2 : ℝ)| := abs_le_max_abs_abs h3 h4
  unfold qNormUp; push_cast
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add a1 a2)

lemma qNormLo_le {z : ℂ} {q : QBox} (h : QBox.Mem z q) : (qNormLo q : ℝ) ≤ ‖z‖ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have lo : ∀ (a b : ℚ) (x : ℝ), (a : ℝ) ≤ x → x ≤ b →
      ((if 0 < a then a else if b < 0 then -b else 0 : ℚ) : ℝ) ≤ |x| := by
    intro a b x ha hb
    split_ifs with p1 p2
    · have : (0 : ℝ) < a := by exact_mod_cast p1
      rw [abs_of_pos (by linarith)]; exact ha
    · have : (b : ℝ) < 0 := by exact_mod_cast p2
      rw [abs_of_neg (by linarith)]; push_cast; linarith
    · simp
  unfold qNormLo; push_cast
  exact max_le ((lo _ _ _ h1 h2).trans (Complex.abs_re_le_norm z)) ((lo _ _ _ h3 h4).trans (Complex.abs_im_le_norm z))

/-- The certificate for an upper bound `‖dh s‖ ≤ ε`, apart from the term checks (`chunkOK`). -/
def certUp (tab : ℕ → ℚ × ℚ) (logF : ℕ → IntervalRat) (σ t : ℚ) (M : ℕ) (claims tclaims : ℕ → QBox) (ε : ℚ) : Bool :=
  sideOK σ t M && tailsOK tab logF σ t M tclaims && decide (qNormUp (totalBox claims tclaims M) ≤ ε)

/-- The certificate for a lower bound `δ ≤ ‖dh s‖`, apart from the term checks (`chunkOK`). -/
def certLo (tab : ℕ → ℚ × ℚ) (logF : ℕ → IntervalRat) (σ t : ℚ) (M : ℕ) (claims tclaims : ℕ → QBox) (δ : ℚ) : Bool :=
  sideOK σ t M && tailsOK tab logF σ t M tclaims && decide (δ ≤ qNormLo (totalBox claims tclaims M))

theorem norm_dh_le_of_certUp {σ t : ℚ} {M : ℕ} {claims tclaims : ℕ → QBox} {ε : ℚ}
    (h : certUp chiTab logN σ t M claims tclaims ε = true)
    (hchunks : ∀ i < M, chunkOK chiTab logN σ t claims (5 * i) 5 = true) :
    ‖dh ((σ : ℂ) + (t : ℂ) * I)‖ ≤ (ε : ℝ) := by
  have hterms := terms_of_chunks hchunks
  simp only [certUp, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hside, htails⟩, hε⟩ := h
  exact (norm_le_qNormUp (mem_totalBox hside hterms htails)).trans (by exact_mod_cast hε)

theorem le_norm_dh_of_certLo {σ t : ℚ} {M : ℕ} {claims tclaims : ℕ → QBox} {δ : ℚ}
    (h : certLo chiTab logN σ t M claims tclaims δ = true)
    (hchunks : ∀ i < M, chunkOK chiTab logN σ t claims (5 * i) 5 = true) :
    (δ : ℝ) ≤ ‖dh ((σ : ℂ) + (t : ℂ) * I)‖ := by
  have hterms := terms_of_chunks hchunks
  simp only [certLo, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hside, htails⟩, hδ⟩ := h
  exact (by exact_mod_cast hδ : (δ : ℝ) ≤ qNormLo (totalBox claims tclaims M)).trans
    (qNormLo_le (mem_totalBox hside hterms htails))

end LeanClassics.DavenportHeilbronn.Eval
