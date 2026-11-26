/-
**Heat-flow rung D4a: HB's row sums as log-derivatives of `H_t`.**

R. Hakimoglu-Brown, arXiv:2610.12803 (not refereed), bounds the kernel sums `S(x,p,t)` and `∂_pS(x,p,t)` without
counting zeros: `S = −Im(H_t'/H_t)(x+ip)` and `∂_pS = −Re(H_t'/H_t)'(x+ip)` (main.tex:1079), and both are bounded by
approximating `H_t` near height `p = 61/20` (Prop. two-density, main.tex:1065-1185). This file proves those two
identities over the canonical zero family of `HeatFlowVelocity` and restates what is left of `TopZeroKernel'` as
HB's own statements.

* `pairKernel_eq_neg_im_at`, `pairKernelDeriv_eq_re_at`: for a zero `a` below height `Y`, the pair kernel
  `K_Y(x − Re a, |Im a|)` is `−Im(1/(z − a) + 1/(z − ā))` and `∂_Y K_Y` is `Re(1/(z − a)² + 1/(z − ā)²)`,
  `z = x + iY`.
* `fam_tsum`: over `famC/famD/famV` (own pair `w, w̄` as one term of weight 1, every other zero weight 1/2), the
  family sum of any kernel equals the plain half-weighted sum over all zeros.
* `S_fam_eq`, `dS_fam_eq`: at a simple zero `w` with `h = Im w > 0`, all zeros of `H_t` of height `≤ h` and `h < Y`,
  `∑ c K_Y(d, v) = −Im L(z)` and `∑ c ∂_Y K_Y(d, v) = −Re L'(z)` with `L = H_t'/H_t`, `z = Re w + iY`, both summable.
  (`P' = 0` and the Hadamard sum are D3's `logDeriv_H_eq_tsum`; the derivative is termwise,
  `hasSum_deriv_of_summable_norm`.)
* `L_neg_conj`, `deriv_L_neg_conj`: `L(−z̄) = −conj L(z)`, `L'(−z̄) = conj L'(z)`, so `S` and `∂_pS` at `−x + ip`
  equal those at `x + ip` (HB: "symmetry permits `x > X`", main.tex:1206).
* Named Props (NOT proved), each one of HB's statements:
  `HeadLemma X` (Lemma head, main.tex:166-169: for `0 ≤ t ≤ 1/5`, a zero with `|Re z| ≤ X` has `|Im z| < 1/5`);
  `TwoDensity X i` (Prop. two-density with `t⁻ = t_i`, `t⁺ = t_{i+1}`, main.tex:1065-1075 and 1248-1249:
  `S(x,p,t) ≥ C_i`, `∂_pS(x,p,t) ≤ G_i` for `x ≥ X`, `t_i ≤ t ≤ t_{i+1}`);
  `TopSimpleAttain i` (`TopZeroKernel' i` without its row-bound clause: simple top zeros + compact attainment).
* `topZeroKernel'_of_twoDensity`: `HeadLemma X`, `TwoDensity X i`, `TopSimpleAttain i` give `TopZeroKernel' i`.
* `deBruijnNewmanConstant_le_heatFlow_of_twoDensity` (+ `_oai`, `_liu`).

`X` is a parameter here (HB: `X = 6·10^10 + 83952 − 1/2`, main.tex:156); D4b/D4c fix it.
NOT A RECORD and not unconditional (Platt–Trudgian 2021: `Λ ≤ 0.2`).
-/
import DbnConverse.HeatFlowVelocity

open Real Set Filter Topology DeBruijnNewman Complex.Hadamard

noncomputable section

namespace DbnConverse.HeatFlow.LogDeriv

open DbnConverse DbnConverse.HeatFlow DbnConverse.HeatFlow.Certificate DbnConverse.HeatFlow.Comparison
  DbnConverse.HeatFlow.Lambda DbnConverse.HeatFlow.Danskin DbnConverse.HeatFlow.ZeroMotion
  DbnConverse.HeatFlow.Hadamard DbnConverse.HeatFlow.Velocity

/-- `L_t = H_t'/H_t`. -/
def L (t : ℝ) (z : ℂ) : ℂ := deriv (H t) z / H t z

/-! ### Pair identities at height `Y` -/

/-- `∂_Y K_Y(d, v)` as two real fractions. -/
lemma pairKernelDeriv_eq_frac {Y d v : ℝ} (h1 : d ^ 2 + (Y - v) ^ 2 ≠ 0) (h2 : d ^ 2 + (Y + v) ^ 2 ≠ 0) :
    pairKernelDeriv Y d v =
      (d ^ 2 - (Y - v) ^ 2) / (d ^ 2 + (Y - v) ^ 2) ^ 2 + (d ^ 2 - (Y + v) ^ 2) / (d ^ 2 + (Y + v) ^ 2) ^ 2 := by
  have hΔ := kΔ_eq Y d v
  have hΔ0 : kΔ (Y ^ 2) (d ^ 2) (v ^ 2) ≠ 0 := by rw [hΔ]; exact mul_ne_zero h1 h2
  unfold pairKernelDeriv
  rw [div_add_div _ _ (pow_ne_zero 2 h1) (pow_ne_zero 2 h2), div_eq_div_iff (pow_ne_zero 2 hΔ0)
    (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h2)), hΔ]
  unfold kw
  ring

lemma re_one_div_sq (a b : ℝ) (h : a ^ 2 + b ^ 2 ≠ 0) :
    (1 / (⟨a, b⟩ : ℂ) ^ 2).re = (a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2) ^ 2 := by
  have e : (⟨a, b⟩ : ℂ) ^ 2 = ⟨a ^ 2 - b ^ 2, 2 * a * b⟩ := by
    apply Complex.ext <;> simp only [sq, Complex.mul_re, Complex.mul_im] <;> ring
  rw [e, Complex.div_re]
  simp only [Complex.normSq_mk, Complex.one_re, Complex.one_im]
  have h' : (a ^ 2 - b ^ 2) * (a ^ 2 - b ^ 2) + 2 * a * b * (2 * a * b) = (a ^ 2 + b ^ 2) ^ 2 := by ring
  rw [h']
  have : (a ^ 2 + b ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h
  field_simp
  ring

lemma den_ne_of_lt {Y d v : ℝ} (hv : |v| < Y) : d ^ 2 + (Y - v) ^ 2 ≠ 0 := by
  have : 0 < Y - v := by linarith [le_abs_self v]
  positivity

lemma den_ne_of_lt' {Y d v : ℝ} (hv : |v| < Y) : d ^ 2 + (Y + v) ^ 2 ≠ 0 := by
  have : 0 < Y + v := by linarith [neg_abs_le v]
  positivity

/-- Reflect an `a` with `Im a ≥ 0` or `< 0` to `⟨Re a, ±|Im a|⟩`. -/
lemma pair_cases (a : ℂ) :
    ((⟨a.re, |a.im|⟩ : ℂ) = a ∧ (⟨a.re, -|a.im|⟩ : ℂ) = (starRingEnd ℂ) a) ∨
    ((⟨a.re, |a.im|⟩ : ℂ) = (starRingEnd ℂ) a ∧ (⟨a.re, -|a.im|⟩ : ℂ) = a) := by
  rcases abs_cases a.im with ⟨h3, _⟩ | ⟨h3, _⟩
  · left; constructor <;> apply Complex.ext <;> simp [h3]
  · right; constructor <;> apply Complex.ext <;> simp [h3]

/-- `K_Y(x − Re a, |Im a|) = −Im(1/(z − a) + 1/(z − ā))` at `z = x + iY`, `|Im a| < Y`. -/
lemma pairKernel_eq_neg_im_at {x Y : ℝ} {a : ℂ} (hY : |a.im| < Y) :
    pairKernel Y (x - a.re) |a.im| =
      -((1 / ((⟨x, Y⟩ : ℂ) - a)).im + (1 / ((⟨x, Y⟩ : ℂ) - (starRingEnd ℂ) a)).im) := by
  have habs : |(|a.im|)| < Y := by rwa [abs_abs]
  have hk := neg_im_pair_logDeriv x Y (x - a.re) |a.im| (den_ne_of_lt habs) (den_ne_of_lt' habs)
  have e1 : (⟨x - (x - a.re), |a.im|⟩ : ℂ) = ⟨a.re, |a.im|⟩ := by congr 1; ring
  have e2 : (⟨x - (x - a.re), -|a.im|⟩ : ℂ) = ⟨a.re, -|a.im|⟩ := by congr 1; ring
  rw [e1, e2] at hk
  rw [← hk]
  rcases pair_cases a with ⟨ea, eb⟩ | ⟨ea, eb⟩
  · rw [ea, eb, Complex.add_im]
  · rw [ea, eb, Complex.add_im]; ring

/-- `∂_Y K_Y(x − Re a, |Im a|) = Re(1/(z − a)² + 1/(z − ā)²)` at `z = x + iY`, `|Im a| < Y`. -/
lemma pairKernelDeriv_eq_re_at {x Y : ℝ} {a : ℂ} (hY : |a.im| < Y) :
    pairKernelDeriv Y (x - a.re) |a.im| =
      (1 / ((⟨x, Y⟩ : ℂ) - a) ^ 2).re + (1 / ((⟨x, Y⟩ : ℂ) - (starRingEnd ℂ) a) ^ 2).re := by
  have habs : |(|a.im|)| < Y := by rwa [abs_abs]
  have h1 := den_ne_of_lt (d := x - a.re) habs
  have h2 := den_ne_of_lt' (d := x - a.re) habs
  rw [pairKernelDeriv_eq_frac h1 h2]
  have s1 : (⟨x, Y⟩ : ℂ) - ⟨a.re, |a.im|⟩ = ⟨x - a.re, Y - |a.im|⟩ := by apply Complex.ext <;> simp
  have s2 : (⟨x, Y⟩ : ℂ) - ⟨a.re, -|a.im|⟩ = ⟨x - a.re, Y + |a.im|⟩ := by
    apply Complex.ext <;> simp
  have r1 := re_one_div_sq (x - a.re) (Y - |a.im|) h1
  have r2 := re_one_div_sq (x - a.re) (Y + |a.im|) h2
  rw [← s1] at r1; rw [← s2] at r2
  rcases pair_cases a with ⟨ea, eb⟩ | ⟨ea, eb⟩
  · rw [ea] at r1; rw [eb] at r2; rw [r1, r2]
  · rw [ea] at r1; rw [eb] at r2; rw [r1, r2]; ring

/-! ### Sums over `Option` -/

lemma tsum_option_eq {ι : Type} (F : Option ι → ℝ) (hF : Summable (fun k : ι => F (some k))) :
    Summable F ∧ ∑' k, F k = F none + ∑' k : ι, F (some k) := by
  have hG : Summable (fun k : Option ι => (Option.casesOn k 0 fun a => F (some a) : ℝ)) := by
    refine (Option.some_injective _).summable_iff ?_ |>.mp hF
    intro k hk; cases k with
    | none => rfl
    | some a => exact absurd ⟨a, rfl⟩ hk
  have hN : Summable (fun k : Option ι => (Option.casesOn k (F none) fun _ => 0 : ℝ)) :=
    summable_of_ne_finset_zero (s := {none}) fun k hk => by
      cases k with
      | none => simp at hk
      | some a => rfl
  have e : F = fun k => (Option.casesOn k (F none) fun _ => 0 : ℝ) + (Option.casesOn k 0 fun a => F (some a) : ℝ) := by
    funext k; cases k <;> simp
  refine ⟨by rw [e]; exact hN.add hG, ?_⟩
  conv_lhs => rw [e]
  rw [hN.tsum_add hG]
  congr 1
  · rw [tsum_eq_single none (fun k hk => by cases k with
      | none => exact absurd rfl hk
      | some a => rfl)]
  · refine ((Option.some_injective _).tsum_eq ?_).symm.trans ?_
    · intro k hk; cases k with
      | none => exact absurd rfl hk
      | some a => exact ⟨a, rfl⟩
    · rfl

/-! ### The family sum of a kernel -/

open Classical in
/-- **Family reduction.** At a simple zero `w`, `Im w > 0`, for any kernel `Kf`, the canonical family sum of
`Kf` equals the half-weighted sum over all zeros (the own pair `w, w̄` gives `Kf 0 (Im w)` twice at weight 1/2). -/
theorem fam_tsum {t : ℝ} {w : ℂ} (hz : H t w = 0) (hd : deriv (H t) w ≠ 0) (hh : 0 < w.im)
    (Kf : ℝ → ℝ → ℝ)
    (hG : Summable (fun k : ZIdx t => (1 / 2 : ℝ) * Kf (w.re - (zv k).re) |(zv k).im|)) :
    Summable (fun k : Option (ZIdx t) => famC w k * Kf (famD w k) (famV w k)) ∧
    ∑' k : Option (ZIdx t), famC w k * Kf (famD w k) (famV w k) =
      ∑' k : ZIdx t, (1 / 2 : ℝ) * Kf (w.re - (zv k).re) |(zv k).im| := by
  set G : ZIdx t → ℝ := fun k => (1 / 2 : ℝ) * Kf (w.re - (zv k).re) |(zv k).im| with hGdef
  have hw0 := ne_zero_of_H_zero hz
  have hdiv := divisor_eq_one hz hd
  set own := ownIdx hdiv hw0
  have hown : zv own = w := zv_ownIdx hdiv hw0
  have hwc : (starRingEnd ℂ) w ≠ w := by
    intro h0; have := congrArg Complex.im h0; simp at this; linarith
  have hdivc : MeromorphicOn.divisor (H t) (Set.univ : Set ℂ) ((starRingEnd ℂ) w) = 1 := by
    rw [divisor_conj]; exact hdiv
  set ownc := conjIdx t own
  have hownc : zv ownc = (starRingEnd ℂ) w := by rw [zv_conjIdx, hown]
  have hsingle : ∀ (F : ZIdx t → ℝ) (a : ℂ) (j : ZIdx t), zv j = a →
      (MeromorphicOn.divisor (H t) (Set.univ : Set ℂ) a = 1) →
      Summable (fun k => if zv k = a then F k else 0) ∧ ∑' k, (if zv k = a then F k else 0) = F j := by
    intro F a j hj ha
    have hz' : ∀ k, k ≠ j → (if zv k = a then F k else 0) = 0 := by
      intro k hk; rw [if_neg]; intro hka; exact hk (index_unique_of_divisor ha hka hj)
    refine ⟨summable_of_ne_finset_zero (s := {j}) fun k hk => hz' k (by simpa using hk), ?_⟩
    rw [tsum_eq_single j hz', if_pos hj]
  obtain ⟨s1, t1⟩ := hsingle G w own hown hdiv
  obtain ⟨s2, t2⟩ := hsingle G _ ownc hownc hdivc
  have hGown : G own = (1 / 2 : ℝ) * Kf 0 w.im := by
    simp only [G, hown, sub_self, abs_of_pos hh]
  have hGownc : G ownc = (1 / 2 : ℝ) * Kf 0 w.im := by
    simp only [G, hownc, Complex.conj_re, sub_self, Complex.conj_im, abs_neg, abs_of_pos hh]
  have hsome : ∀ k : ZIdx t, famC w (some k) * Kf (famD w (some k)) (famV w (some k)) =
      G k - (if zv k = w then G k else 0) - (if zv k = (starRingEnd ℂ) w then G k else 0) := by
    intro k
    simp only [famC, famD, famV, OwnPair]
    by_cases h1 : zv k = w
    · have h2 : zv k ≠ (starRingEnd ℂ) w := by rw [h1]; exact fun e => hwc e.symm
      have hwc' : w ≠ (starRingEnd ℂ) w := fun e => hwc e.symm
      simp [h1, h2, hwc']
    · by_cases h2 : zv k = (starRingEnd ℂ) w
      · simp [h1, h2, hwc]
      · simp only [h1, h2, or_self, if_false, G]; ring
  have hS : Summable (fun k : ZIdx t => famC w (some k) * Kf (famD w (some k)) (famV w (some k))) := by
    simp_rw [hsome]; exact (hG.sub s1).sub s2
  obtain ⟨hsum, heq⟩ := tsum_option_eq (fun k => famC w k * Kf (famD w k) (famV w k)) hS
  refine ⟨hsum, ?_⟩
  rw [heq]
  simp_rw [hsome]
  rw [(hG.sub s1).tsum_sub s2, hG.tsum_sub s1, t1, t2, hGown, hGownc]
  simp only [famC, famD, famV, one_mul]
  ring

/-! ### `S` and `∂_pS` as log-derivatives -/

lemma zeros_below {t : ℝ} {h : ℝ} (hzeros : ∀ u : ℂ, H t u = 0 → |u.im| ≤ h) (k : ZIdx t) : |(zv k).im| ≤ h :=
  hzeros _ (H_zv t k)

lemma dist_ge_of_below {z a : ℂ} {h : ℝ} (ha : |a.im| ≤ h) : z.im - h ≤ ‖z - a‖ := by
  have h1 : |(z - a).im| ≤ ‖z - a‖ := Complex.abs_im_le_norm _
  have h2 : (z - a).im = z.im - a.im := Complex.sub_im z a
  rw [h2] at h1
  linarith [le_abs_self (z.im - a.im), le_abs_self a.im]

lemma summable_gterm_at {t : ℝ} {h : ℝ} (hzeros : ∀ u : ℂ, H t u = 0 → |u.im| ≤ h) {z : ℂ} (hz : h < z.im) :
    Summable (fun k : ZIdx t => gterm z (zv k)) := by
  refine Summable.of_norm_bounded ((summable_inv_sq_zeros t).mul_left (‖z‖ * (‖z‖ + (z.im - h)) / (z.im - h)))
    fun k => norm_gterm_le (zv_ne_zero k) (by linarith) le_rfl (dist_ge_of_below (zeros_below hzeros k))

lemma H_ne_zero_above {t : ℝ} {h : ℝ} (hzeros : ∀ u : ℂ, H t u = 0 → |u.im| ≤ h) {z : ℂ} (hz : h < z.im) :
    H t z ≠ 0 := by
  intro h0
  have := hzeros z h0
  linarith [le_abs_self z.im]

/-- The compensators `Im(1/z_k)` are summable with sum `0` (reflection), when all zeros lie in `|Im| ≤ h`. -/
lemma compensators {t : ℝ} {h : ℝ} (hzeros : ∀ u : ℂ, H t u = 0 → |u.im| ≤ h) :
    Summable (fun k : ZIdx t => (1 / zv k).im) ∧ ∑' k : ZIdx t, (1 / zv k).im = 0 := by
  refine ⟨Summable.of_norm_bounded ((summable_inv_sq_zeros t).mul_left h)
      fun k => by rw [Real.norm_eq_abs]; exact abs_im_inv_le (zv_ne_zero k) (zeros_below hzeros k), ?_⟩
  have e := tsum_conj t (fun a => (1 / a).im)
  have e2 : ∀ a : ℂ, (1 / (starRingEnd ℂ) a).im = -(1 / a).im := by
    intro a; rw [one_div, one_div, ← map_inv₀, Complex.conj_im]
  simp only [e2, tsum_neg] at e
  linarith

/-- **`S = −Im L`.** -/
theorem S_fam_eq {t : ℝ} {w : ℂ} (hz : H t w = 0) (hd : deriv (H t) w ≠ 0) (hh : 0 < w.im)
    (hzeros : ∀ u : ℂ, H t u = 0 → |u.im| ≤ w.im) {Y : ℝ} (hY : w.im < Y) :
    Summable (fun k : Option (ZIdx t) => famC w k * pairKernel Y (famD w k) (famV w k)) ∧
    ∑' k : Option (ZIdx t), famC w k * pairKernel Y (famD w k) (famV w k) = -(L t ⟨w.re, Y⟩).im := by
  set z : ℂ := ⟨w.re, Y⟩ with hzdef
  have hzim : z.im = Y := rfl
  have hbelow : ∀ k : ZIdx t, |(zv k).im| < Y := fun k => (zeros_below hzeros k).trans_lt hY
  have hsg := summable_gterm_at hzeros (z := z) (by rw [hzim]; exact hY)
  obtain ⟨sB, tB⟩ := compensators hzeros
  set A : ZIdx t → ℝ := fun k => (1 / (z - zv k)).im
  have hA : Summable A := by
    have e : A = fun k => (gterm z (zv k)).im - (1 / zv k).im := by
      funext k; simp only [A, gterm, Complex.add_im]; ring
    rw [e]; exact (Complex.imCLM.summable hsg).sub sB
  set Ac : ZIdx t → ℝ := fun k => (1 / (z - (starRingEnd ℂ) (zv k))).im
  have sAc : Summable Ac := summable_conj t (F := fun a => (1 / (z - a)).im) hA
  have tAc : ∑' k, Ac k = ∑' k, A k := tsum_conj t (fun a => (1 / (z - a)).im)
  have hGk : ∀ k : ZIdx t, (1 / 2 : ℝ) * pairKernel Y (w.re - (zv k).re) |(zv k).im| = -(1 / 2) * (A k + Ac k) := by
    intro k; rw [pairKernel_eq_neg_im_at (hbelow k)]; ring
  have hG : Summable (fun k : ZIdx t => (1 / 2 : ℝ) * pairKernel Y (w.re - (zv k).re) |(zv k).im|) := by
    simp_rw [hGk]; exact (hA.add sAc).mul_left _
  obtain ⟨hs, he⟩ := fam_tsum hz hd hh (pairKernel Y) hG
  refine ⟨hs, ?_⟩
  rw [he]
  simp_rw [hGk]
  rw [tsum_mul_left, hA.tsum_add sAc, tAc]
  have hL : L t z = ∑' k : ZIdx t, gterm z (zv k) :=
    logDeriv_H_eq_tsum t (H_ne_zero_above hzeros (by rw [hzim]; exact hY))
  rw [hL, Complex.im_tsum hsg]
  have e : ∑' k : ZIdx t, (gterm z (zv k)).im = ∑' k, A k + ∑' k : ZIdx t, (1 / zv k).im := by
    rw [← hA.tsum_add sB]; exact tsum_congr fun k => by simp [A, gterm]
  rw [e, tB]
  try ring

/-- Termwise derivative of the Hadamard sum: `L'(z) = −∑ 1/(z − z_k)²` above the zeros. -/
theorem hasSum_deriv_L {t : ℝ} {h : ℝ} (hzeros : ∀ u : ℂ, H t u = 0 → |u.im| ≤ h) {z : ℂ} (hz : h < z.im) :
    HasSum (fun k : ZIdx t => -(1 / (z - zv k) ^ 2)) (deriv (L t) z) := by
  set r : ℝ := (z.im - h) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set U := Metric.ball z r
  have hU : IsOpen U := Metric.isOpen_ball
  have hzU : z ∈ U := Metric.mem_ball_self hr0
  -- points of `U` sit above the zeros by at least `r`
  have hUim : ∀ u ∈ U, h + r < u.im := by
    intro u hu
    have h1 : |(u - z).im| ≤ ‖u - z‖ := Complex.abs_im_le_norm _
    have h2 : ‖u - z‖ < r := by rw [← dist_eq_norm]; exact hu
    rw [Complex.sub_im] at h1
    have := neg_abs_le (u.im - z.im)
    rw [hr] at h2 ⊢; linarith
  have hUnorm : ∀ u ∈ U, ‖u‖ ≤ ‖z‖ + r := by
    intro u hu
    have h2 : ‖u - z‖ < r := by rw [← dist_eq_norm]; exact hu
    have := norm_le_insert' u z
    linarith [norm_sub_norm_le u z]
  have hne : ∀ u ∈ U, ∀ k : ZIdx t, u - zv k ≠ 0 := by
    intro u hu k h0
    have hb := zeros_below hzeros k
    have := hUim u hu
    rw [sub_eq_zero] at h0; rw [h0] at this
    linarith [le_abs_self (zv k).im]
  have hdiff : ∀ k : ZIdx t, DifferentiableOn ℂ (fun u => gterm u (zv k)) U := by
    intro k u hu
    unfold gterm
    refine (DifferentiableAt.add ?_ (differentiableAt_const _)).differentiableWithinAt
    exact (differentiableAt_const _).div ((differentiableAt_id).sub (differentiableAt_const _)) (hne u hu k)
  have hbound : ∀ k : ZIdx t, ∀ u ∈ U,
      ‖gterm u (zv k)‖ ≤ (‖z‖ + r) * ((‖z‖ + r) + r) / r * ‖zv k‖⁻¹ ^ 2 := by
    intro k u hu
    refine norm_gterm_le (zv_ne_zero k) hr0 (hUnorm u hu) ?_
    have := dist_ge_of_below (z := u) (zeros_below hzeros k)
    linarith [hUim u hu]
  have hHS := Complex.hasSum_deriv_of_summable_norm ((summable_inv_sq_zeros t).mul_left _) hdiff hU hbound hzU
  -- the termwise derivatives
  have hdk : ∀ k : ZIdx t, deriv (fun u => gterm u (zv k)) z = -(1 / (z - zv k) ^ 2) := by
    intro k
    have hz0 : z - zv k ≠ 0 := hne z hzU k
    have h1 : HasDerivAt (fun u => gterm u (zv k)) (-(1 : ℂ) / (z - zv k) ^ 2) z := by
      unfold gterm
      have := ((hasDerivAt_id z).sub_const (zv k)).inv hz0
      simp only [id, one_div] at this ⊢
      exact this.add_const _
    rw [h1.deriv]; ring
  simp_rw [hdk] at hHS
  -- `L` agrees with the sum near `z`
  have heq : (fun u => ∑' k : ZIdx t, gterm u (zv k)) =ᶠ[𝓝 z] L t := by
    filter_upwards [hU.mem_nhds hzU] with u hu
    have hu' : h < u.im := by linarith [hUim u hu]
    exact (logDeriv_H_eq_tsum t (H_ne_zero_above hzeros hu')).symm
  rwa [heq.deriv_eq] at hHS

/-- **`∂_pS = −Re L'`.** -/
theorem dS_fam_eq {t : ℝ} {w : ℂ} (hz : H t w = 0) (hd : deriv (H t) w ≠ 0) (hh : 0 < w.im)
    (hzeros : ∀ u : ℂ, H t u = 0 → |u.im| ≤ w.im) {Y : ℝ} (hY : w.im < Y) :
    Summable (fun k : Option (ZIdx t) => famC w k * pairKernelDeriv Y (famD w k) (famV w k)) ∧
    ∑' k : Option (ZIdx t), famC w k * pairKernelDeriv Y (famD w k) (famV w k) =
      -(deriv (L t) ⟨w.re, Y⟩).re := by
  set z : ℂ := ⟨w.re, Y⟩ with hzdef
  have hzim : z.im = Y := rfl
  have hbelow : ∀ k : ZIdx t, |(zv k).im| < Y := fun k => (zeros_below hzeros k).trans_lt hY
  have hHS := hasSum_deriv_L hzeros (z := z) (by rw [hzim]; exact hY)
  set A : ZIdx t → ℝ := fun k => (1 / (z - zv k) ^ 2).re
  have hAS : HasSum A (-(deriv (L t) z).re) := by
    have := (Complex.reCLM.hasSum hHS.neg)
    simp only [neg_neg, Complex.reCLM_apply] at this
    convert this using 1
  have hA := hAS.summable
  set Ac : ZIdx t → ℝ := fun k => (1 / (z - (starRingEnd ℂ) (zv k)) ^ 2).re
  have sAc : Summable Ac := summable_conj t (F := fun a => (1 / (z - a) ^ 2).re) hA
  have tAc : ∑' k, Ac k = ∑' k, A k := tsum_conj t (fun a => (1 / (z - a) ^ 2).re)
  have hGk : ∀ k : ZIdx t, (1 / 2 : ℝ) * pairKernelDeriv Y (w.re - (zv k).re) |(zv k).im| =
      (1 / 2) * (A k + Ac k) := by
    intro k; rw [pairKernelDeriv_eq_re_at (hbelow k)]
  have hG : Summable (fun k : ZIdx t => (1 / 2 : ℝ) * pairKernelDeriv Y (w.re - (zv k).re) |(zv k).im|) := by
    simp_rw [hGk]; exact (hA.add sAc).mul_left _
  obtain ⟨hs, he⟩ := fam_tsum hz hd hh (pairKernelDeriv Y) hG
  refine ⟨hs, ?_⟩
  rw [he]
  simp_rw [hGk]
  rw [tsum_mul_left, hA.tsum_add sAc, tAc, hAS.tsum_eq]
  ring

/-! ### Symmetry: `x ↦ −x` -/

lemma deriv_H_neg (t : ℝ) (u : ℂ) : deriv (H t) (-u) = -deriv (H t) u := by
  have h := deriv_comp_neg (f := H t) (x := u)
  have he : (fun x => H t (-x)) = H t := funext fun x => H_neg t x
  rw [he] at h
  rw [h, neg_neg]

lemma deriv_H_conj (t : ℝ) (u : ℂ) : deriv (H t) ((starRingEnd ℂ) u) = (starRingEnd ℂ) (deriv (H t) u) := by
  have h := ((differentiable_H t u).hasDerivAt).conj_conj
  have he : (starRingEnd ℂ ∘ H t ∘ starRingEnd ℂ) = H t := by
    funext x; simp [Function.comp, H_conj]
  rw [he] at h
  exact h.deriv

lemma L_neg (t : ℝ) (u : ℂ) : L t (-u) = -L t u := by
  simp only [L, deriv_H_neg, H_neg, neg_div]

lemma L_conj (t : ℝ) (u : ℂ) : L t ((starRingEnd ℂ) u) = (starRingEnd ℂ) (L t u) := by
  simp only [L, deriv_H_conj, H_conj, map_div₀]

lemma L_neg_conj (t : ℝ) (u : ℂ) : L t (-(starRingEnd ℂ) u) = -(starRingEnd ℂ) (L t u) := by
  rw [L_neg, L_conj]

lemma deriv_L_neg (t : ℝ) (u : ℂ) : deriv (L t) (-u) = deriv (L t) u := by
  have h := deriv_comp_neg (f := L t) (x := u)
  have he : (fun x => L t (-x)) = fun x => -L t x := funext fun x => L_neg t x
  rw [he] at h
  have hn : deriv (fun x => -L t x) u = -deriv (L t) u := deriv.neg (f := L t)
  rw [hn] at h
  linear_combination h

lemma differentiableAt_L {t : ℝ} {u : ℂ} (hu : H t u ≠ 0) : DifferentiableAt ℂ (L t) u :=
  ((differentiable_H t).analyticAt u).deriv.differentiableAt.div (differentiable_H t u) hu

lemma deriv_L_conj {t : ℝ} {u : ℂ} (hu : H t u ≠ 0) :
    deriv (L t) ((starRingEnd ℂ) u) = (starRingEnd ℂ) (deriv (L t) u) := by
  have h := (differentiableAt_L hu).hasDerivAt.conj_conj
  have he : (starRingEnd ℂ ∘ L t ∘ starRingEnd ℂ) = L t := by
    funext x; simp [Function.comp, L_conj]
  rw [he] at h
  exact h.deriv

lemma deriv_L_neg_conj {t : ℝ} {u : ℂ} (hu : H t u ≠ 0) :
    deriv (L t) (-(starRingEnd ℂ) u) = (starRingEnd ℂ) (deriv (L t) u) := by
  rw [deriv_L_neg, deriv_L_conj hu]

/-- `S` is even in `x`. -/
lemma neg_im_L_neg (t x Y : ℝ) : -(L t ⟨-x, Y⟩).im = -(L t ⟨x, Y⟩).im := by
  have e : (⟨-x, Y⟩ : ℂ) = -(starRingEnd ℂ) ⟨x, Y⟩ := by apply Complex.ext <;> simp
  rw [e, L_neg_conj]
  simp

/-- `∂_pS` is even in `x`. -/
lemma neg_re_deriv_L_neg {t x Y : ℝ} (hu : H t ⟨x, Y⟩ ≠ 0) :
    -(deriv (L t) ⟨-x, Y⟩).re = -(deriv (L t) ⟨x, Y⟩).re := by
  have e : (⟨-x, Y⟩ : ℂ) = -(starRingEnd ℂ) ⟨x, Y⟩ := by apply Complex.ext <;> simp
  rw [e, deriv_L_neg_conj hu]
  simp

/-! ### HB's statements as named Props, and the assembly -/

/-- **Named hypothesis (NOT proved): HB's Lemma head** (main.tex:166-169). For `0 ≤ t ≤ 1/5`, a zero of `H_t` with
`|Re z| ≤ X` satisfies `|Im z| < 1/5`. (HB derive it from Polymath's wall 8.4(a) and Platt's verification; D4b.) -/
def HeadLemma (X : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) (1 / 5), ∀ z : ℂ, H t z = 0 → |z.re| ≤ X → |z.im| < 1 / 5

/-- **Named hypothesis (NOT proved): HB's Prop. two-density on row `i`** (main.tex:1065-1075, applied with
`t⁻ = t_i`, `t⁺ = t_{i+1}` at main.tex:1248-1249). For `x ≥ X` and `t_i ≤ t ≤ t_{i+1}`,
`S(x,p,t) = −Im L_t(x+ip) ≥ C_i` and `∂_pS(x,p,t) = −Re L_t'(x+ip) ≤ G_i`, `p = 61/20`. (D4c.) -/
def TwoDensity (X : ℝ) (i : ℕ) : Prop :=
  ∀ t ∈ Icc (tRow i) (tRow (i + 1)), ∀ x : ℝ, X ≤ x →
    CRow i ≤ -(L t ⟨x, p⟩).im ∧ -(deriv (L t) ⟨x, p⟩).re ≤ GRow i

/-- **Named hypothesis (NOT proved):** `TopZeroKernel' i` without its row-bound clause: at each row point with
`1/25 < M x ≤ q_i`, finitely many simple top zeros (D5) and compact attainment of the top just right of `x`. -/
def TopSimpleAttain (i : ℕ) : Prop :=
  ∀ x ∈ Ico (tRow i) (tRow (i + 1)), 1 / 25 < topHeight x → topHeight x ≤ qRow i →
    ∃ (n : ℕ) (w₀ : Fin n → ℂ),
      (∀ j, H x (w₀ j) = 0) ∧ (∀ j, deriv (H x) (w₀ j) ≠ 0) ∧
      (∀ j, 0 < (w₀ j).im) ∧ (∀ j, (w₀ j).im ^ 2 = topHeight x) ∧
      (∀ ε > 0, ∀ᶠ s in 𝓝[>] x, ∃ z, H s z = 0 ∧ topHeight s ≤ z.im ^ 2 ∧ ∃ j, ‖z - w₀ j‖ < ε)

lemma p_pos : (0 : ℝ) < p := by norm_num [p]

lemma tRow_le_fifth {i : ℕ} (hi : i < 24) : tRow (i + 1) ≤ 1 / 5 := by
  have := tRow_mono (show i + 1 ≤ 24 by omega)
  rw [tRow_24] at this
  linarith

/-- **D4a.** HB's Lemma head and Prop. two-density turn `TopSimpleAttain i` into `TopZeroKernel' i`. -/
theorem topZeroKernel'_of_twoDensity {X : ℝ} {i : ℕ} (hi : i < 24) (hhead : HeadLemma X)
    (htwo : TwoDensity X i) (hk : TopSimpleAttain i) : TopZeroKernel' i := by
  intro x hx hlo hhi
  obtain ⟨n, w₀, hzero, hsimp, hpos, hsq, hatt⟩ := hk x hx hlo hhi
  refine ⟨n, w₀, hzero, hsimp, hpos, hsq, hatt, fun j => ?_⟩
  set w := w₀ j
  have hM : 0 < topHeight x := by linarith
  have hzeros : ∀ u : ℂ, H x u = 0 → |u.im| ≤ w.im := by
    intro u hu
    have h1 := im_sq_le_topHeight hM hu
    rw [← hsq j] at h1
    have := sq_le_sq.mp h1
    rwa [abs_of_pos (hpos j)] at this
  -- `h > 1/5`
  have hfifth : 1 / 5 < w.im := by
    have h2 : (1 / 5 : ℝ) ^ 2 < w.im ^ 2 := by rw [hsq j]; linarith
    by_contra hc
    push_neg at hc
    nlinarith [hpos j]
  -- `h < p`
  have hp : w.im < p := by
    have h2 : w.im ^ 2 < p ^ 2 := by rw [hsq j]; exact hhi.trans_lt (qRow_lt_p_sq hi)
    exact lt_of_pow_lt_pow_left₀ 2 p_pos.le h2
  -- the top zero lies beyond `X`
  have hxt : x ∈ Icc (0 : ℝ) (1 / 5) := ⟨(tRow_nonneg i).trans hx.1, hx.2.le.trans (tRow_le_fifth hi)⟩
  have hfar : X < |w.re| := by
    by_contra hc
    push_neg at hc
    have := hhead x hxt w (hzero j) hc
    rw [abs_of_pos (hpos j)] at this
    linarith
  obtain ⟨sS, eS⟩ := S_fam_eq (hzero j) (hsimp j) (hpos j) hzeros hp
  obtain ⟨sD, eD⟩ := dS_fam_eq (hzero j) (hsimp j) (hpos j) hzeros hp
  have hxi : x ∈ Icc (tRow i) (tRow (i + 1)) := ⟨hx.1, hx.2.le⟩
  obtain ⟨hC, hG⟩ := htwo x hxi |w.re| hfar.le
  have hHne : H x ⟨w.re, p⟩ ≠ 0 := H_ne_zero_above hzeros (show w.im < (⟨w.re, p⟩ : ℂ).im from hp)
  have hHne' : H x ⟨|w.re|, p⟩ ≠ 0 := H_ne_zero_above hzeros (show w.im < (⟨|w.re|, p⟩ : ℂ).im from hp)
  have eC : -(L x ⟨|w.re|, p⟩).im = -(L x ⟨w.re, p⟩).im := by
    rcases abs_cases w.re with ⟨h3, _⟩ | ⟨h3, _⟩
    · rw [h3]
    · rw [h3, neg_im_L_neg]
  have eG : -(deriv (L x) ⟨|w.re|, p⟩).re = -(deriv (L x) ⟨w.re, p⟩).re := by
    rcases abs_cases w.re with ⟨h3, _⟩ | ⟨h3, _⟩
    · rw [h3]
    · rw [h3, neg_re_deriv_L_neg hHne]
  exact ⟨sS, sD, by rw [eS, ← eC]; exact hC, by rw [eD, ← eG]; exact hG⟩

/-- **D4a bound.** For `1/2 ≤ b ≤ 7/8`: `ZetaZeroFreeRight b`, HB's Lemma head and Prop. two-density (24 rows, any
`X`), and the 24 Props `TopSimpleAttain i` give `Λ ≤ 13963/100000`. -/
theorem deBruijnNewmanConstant_le_heatFlow_of_twoDensity {b X : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 7 / 8)
    (hb : ZetaZeroFreeRight b) (hhead : HeadLemma X) (htwo : ∀ i < 24, TwoDensity X i)
    (hk : ∀ i < 24, TopSimpleAttain i) :
    deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  deBruijnNewmanConstant_le_heatFlow_of_rowBounds hb1 hb2 hb fun i hi =>
    topZeroKernel'_of_twoDensity hi hhead (htwo i hi) (hk i hi)

/-- The `b = 7/8` instance (`OAIQuasiRH`). -/
theorem deBruijnNewmanConstant_le_heatFlow_of_twoDensity_oai {X : ℝ} (hq : OAIQuasiRH) (hhead : HeadLemma X)
    (htwo : ∀ i < 24, TwoDensity X i) (hk : ∀ i < 24, TopSimpleAttain i) :
    deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  deBruijnNewmanConstant_le_heatFlow_of_rowBounds_oai hq fun i hi =>
    topZeroKernel'_of_twoDensity hi hhead (htwo i hi) (hk i hi)

/-- The Liu instance (`LiuHalfPlane`; Liu arXiv:2610.12234, not yet refereed). -/
theorem deBruijnNewmanConstant_le_heatFlow_of_twoDensity_liu {X : ℝ} (hq : LiuHalfPlane) (hhead : HeadLemma X)
    (htwo : ∀ i < 24, TwoDensity X i) (hk : ∀ i < 24, TopSimpleAttain i) :
    deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  deBruijnNewmanConstant_le_heatFlow_of_rowBounds_liu hq fun i hi =>
    topZeroKernel'_of_twoDensity hi hhead (htwo i hi) (hk i hi)

end DbnConverse.HeatFlow.LogDeriv
