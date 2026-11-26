import ConnesCvS.CountX3Err
import ConnesCvS.CountX3Chk0
import ConnesCvS.CountX3Chk1
import ConnesCvS.CountX3Chk2
import ConnesCvS.CountX3Chk3
import ConnesCvS.CountX3Chk4
import ConnesCvS.EntryBoxX3Big

/-!
# Connes x = 3, Lean rung XL-6: the count `n_−(O_N − 4/5) ≤ 4` for every `N`, no hypothesis

`CountX3.count_nat` reduces the count
for every `N` to `LowPD w`, positive definiteness of one 100 × 100 real matrix `Yr + Σ_r w_r w_rᵀ`. Here `LowPD wX` is
proved for four generated vectors `wX` (scale `2^-40`): every entry is within `10^-8` of the integer matrix `MX / 2^80`
(`CountX3Err.entry_err`, inputs from XL-3's boxes and kernel checks), and `MX − σ I` has a rounded `L D Lᵀ`
certificate (`σ = 0.15`, residual `ρ`, `100ρ/2^80 ≈ 2.0e-4`; kernel `decide` in `CountX3Chk1..4`), so
`CertTools.quad_ge_of_certr` gives `xᵀ(Yr + Σ w wᵀ)x ≥ (0.15 − 2.0e-4 − 10^-6)|x|²`.

| Lean name | statement |
|---|---|
| `wX` | the four count vectors (`wX r n = wL[r][n−1]/2^40`, zero above 100) |
| `inputs` | XL-3 boxes for `b_n`, `a_n`, the `T(j)` enclosure, and the `gG` centre bound (`CountX3Err.Inputs`) |
| **`lowPD_x3`** | `CountX3.LowPD wX`, no hypothesis |
| **`count_x3_nat`** | every `N`, every `x ≠ 0` on `{1..N}`: `0 < Σ O x x − (4/5) Σ x² + Σ_{r<4} (wX_r·x)²` |
| **`count_x3`** | the same over `WindowSign.pos N ⊆ ℤ` (the indexing of `OddPD`): (C1) of `Lehmann.lehmann` with `ν = 4/5`, `m = 4` |

Margins (generator, float): eigenvalues of `X = Yr` 1..6: −11.53, −1.188, −0.79997, −0.1944, +0.1986, +0.358; least
eigenvalue of `Yr + Σ w wᵀ` 0.1986; certificate shift σ = 0.15. No `sorry`, no new axiom.
-/

open Real Finset

noncomputable section

namespace ConnesCvS.CountX3Cert

open ConnesCvS WindowSign WeilCvSX3 EntryBoundsX3 TailBoundX3 CountGram CountX3 CountX3Defs CountX3Err PsdCert
  CertTools

/-! ## The inputs -/

lemma two_pow_cast (k : ℕ) : (((2 ^ k : ℕ)) : ℝ) = 2 ^ k := by push_cast; ring

lemma Tn_real {a : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ 100) :
    (Tn a : ℝ) ≤ 2 ^ 60 * ∑ t ∈ range (2 * a), 1 / ((t : ℝ) + 100 + 1 - a) ∧
      2 ^ 60 * ∑ t ∈ range (2 * a), 1 / ((t : ℝ) + 100 + 1 - a) ≤ (Tn a : ℝ) + 2 * a := by
  unfold Tn; rw [lsum_eq]; push_cast
  rw [mul_sum]
  have hterm : ∀ t ∈ range (2 * a), (((2 ^ 60 : ℤ) / ((t : ℤ) + 101 - a) : ℤ) : ℝ) ≤ 2 ^ 60 * (1 / ((t : ℝ) + 100 + 1 - a)) ∧
      2 ^ 60 * (1 / ((t : ℝ) + 100 + 1 - a)) ≤ (((2 ^ 60 : ℤ) / ((t : ℤ) + 101 - a) : ℤ) : ℝ) + 1 := by
    intro t _
    have hpos : (0 : ℤ) < (t : ℤ) + 101 - a := by omega
    obtain ⟨b1, b2⟩ := ediv_bounds (2 ^ 60) ((t : ℤ) + 101 - a) hpos
    have e : (((2 ^ 60 : ℤ)) : ℝ) / (((t : ℤ) + 101 - a : ℤ) : ℝ) = 2 ^ 60 * (1 / ((t : ℝ) + 100 + 1 - a)) := by
      push_cast; ring_nf
    rw [e] at b1 b2
    constructor <;> linarith
  constructor
  · exact sum_le_sum fun t ht => (hterm t ht).1
  · have := sum_le_sum fun t ht => (hterm t ht).2
    rw [sum_add_distrib] at this
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
    push_cast at this; linarith

lemma T_encl {a : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ 100) :
    τc TcL a ≤ Tg 100 a ∧ Tg 100 a ≤ τc TcL a + 2 / 2 ^ 60 := by
  have hc : TcI TcL a = Tn a / (2 * a) := by
    have := chkT
    unfold TcOK at this
    simp only [List.all_eq_true, List.mem_range', decide_eq_true_eq] at this
    obtain ⟨k, hk, e⟩ : ∃ k < 100, a = 1 + k := ⟨a - 1, by omega, by omega⟩
    have := this a ⟨k, hk, by omega⟩
    exact_mod_cast this
  have hpos : (0 : ℤ) < 2 * a := by omega
  obtain ⟨c1, c2⟩ := ediv_bounds (Tn a) (2 * a) hpos
  rw [← hc] at c1 c2
  obtain ⟨t1, t2⟩ := Tn_real ha1 ha
  have ha1r : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have har : (0 : ℝ) < 2 * a := by linarith
  unfold τc Tg
  set sS := ∑ t ∈ range (2 * a), 1 / ((t : ℝ) + 100 + 1 - a)
  push_cast at c1 c2 ⊢
  have hS : (0 : ℝ) < 2 ^ 60 := by positivity
  constructor
  · rw [div_le_div_iff₀ hS har]
    have : (TcI TcL a : ℝ) ≤ (Tn a : ℝ) / (2 * a) := c2
    rw [le_div_iff₀ har] at this
    nlinarith
  · rw [← add_div, div_le_div_iff₀ har hS]
    have : (Tn a : ℝ) / (2 * a) - 1 < (TcI TcL a : ℝ) := c1
    rw [div_sub_one har.ne', div_lt_iff₀ har] at this
    nlinarith

lemma G_cert (a b : ℕ) (ha1 : 1 ≤ a) (ha : a ≤ 100) (hb1 : 1 ≤ b) (hb : b ≤ 100) :
    (a = b → |TcI TcL a * qq a + 402 * 2 ^ 60| ≤ 2 ^ 60 * (2 * qq a)) ∧
    (a ≠ b → |(a : ℤ) ^ 2 * TcI TcL a - (b : ℤ) ^ 2 * TcI TcL b| ≤ 2 ^ 60 * |(a : ℤ) ^ 2 - (b : ℤ) ^ 2|) := by
  have := chkG
  unfold GcOK at this
  simp only [List.all_eq_true, List.mem_range'] at this
  have h := this a ⟨a - 1, by omega, by omega⟩ b ⟨b - 1, by omega, by omega⟩
  constructor
  · intro hab; subst hab; simpa using h
  · intro hab; simpa [hab] using h

theorem inputs : Inputs EntryBoxX3Big.bM EntryBoxX3Big.aM TcL where
  hb n h1 h2 := by
    have := EntryBoxX3Big.bW3_box h1 h2
    rw [bW3_nat, two_pow_cast, two_pow_cast] at this
    simpa [βc, bcI, EntryBoxX3Big.bc, EntryBoxX3Big.SB, EntryBoxX3Big.DB] using this
  ha n h1 h2 := by
    have := EntryBoxX3Big.aW3_box h1 h2
    rw [two_pow_cast, two_pow_cast] at this
    simpa [αc, acI, EntryBoxX3Big.ac, EntryBoxX3Big.SB, EntryBoxX3Big.DA] using this
  hT n h1 h2 := T_encl h1 h2
  hG a b ha1 ha hb1 hb hab := by
    have h := (G_cert a b ha1 ha hb1 hb).2 hab
    have hr : |(((a : ℤ) ^ 2 * TcI TcL a - (b : ℤ) ^ 2 * TcI TcL b : ℤ) : ℝ)| ≤
        (2 : ℝ) ^ 60 * |(((a : ℤ) ^ 2 - (b : ℤ) ^ 2 : ℤ) : ℝ)| := by exact_mod_cast h
    have hY : ((((a : ℤ) ^ 2 - (b : ℤ) ^ 2 : ℤ)) : ℝ) = (a : ℝ) ^ 2 - (b : ℝ) ^ 2 := by push_cast; ring
    rw [hY] at hr
    unfold τc
    have e : (a : ℝ) ^ 2 * ((TcI TcL a : ℝ) / 2 ^ 60) - (b : ℝ) ^ 2 * ((TcI TcL b : ℝ) / 2 ^ 60) =
        (((a : ℤ) ^ 2 * TcI TcL a - (b : ℤ) ^ 2 * TcI TcL b : ℤ) : ℝ) / 2 ^ 60 := by push_cast; ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 60), div_le_iff₀ (by positivity)]
    linarith
  hGd a ha1 ha := by
    have h := (G_cert a a ha1 ha ha1 ha).1 rfl
    have hr : |(((TcI TcL a * qq a + 402 * 2 ^ 60 : ℤ)) : ℝ)| ≤ (2 : ℝ) ^ 60 * (2 * ((qq a : ℤ) : ℝ)) := by
      exact_mod_cast h
    rw [qq_cast] at hr
    have hq : (0 : ℝ) < 201 ^ 2 - 4 * (a : ℝ) ^ 2 := qq_pos ha
    have hD : (0 : ℝ) < 2 ^ 60 * (2 * (201 ^ 2 - 4 * (a : ℝ) ^ 2)) := by positivity
    unfold τc
    have e : (TcI TcL a : ℝ) / 2 ^ 60 / 2 + 201 / (201 ^ 2 - 4 * (a : ℝ) ^ 2) =
        (((TcI TcL a * qq a + 402 * 2 ^ 60 : ℤ)) : ℝ) / (2 ^ 60 * (2 * (201 ^ 2 - 4 * (a : ℝ) ^ 2))) := by
      push_cast; rw [qq_cast]; field_simp; ring
    rw [e, abs_div, abs_of_pos hD, div_le_iff₀ hD, one_mul]
    exact hr

/-! ## The certificate -/

lemma rows_all : ∀ i < 100, (LrL.getD i []).length ≤ 100 ∧ ∀ j < 100,
    |MX i j - (if i = j then sigC else 0) - dot3 (LrL.getD i []) DL (LrL.getD j [])| ≤ rhoC := by
  intro i hi
  have h1 : certRows 100 MX LrL DL sigC rhoC i 1 = true := by
    rcases (show i < 25 ∨ (25 ≤ i ∧ i < 50) ∨ (50 ≤ i ∧ i < 75) ∨ 75 ≤ i by omega) with h | ⟨h, h'⟩ | ⟨h, h'⟩ | h
    · exact chk_0 i (by omega) h
    · exact chk_25 i h h'
    · exact chk_50 i h h'
    · exact chk_75 i h hi
  unfold certRows at h1
  simp only [List.all_eq_true, List.mem_range', List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1 i ⟨0, by omega, by omega⟩

theorem certX : certOKr 100 MX LrL DL sigC rhoC = true := by
  unfold certOKr
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨fun k hk => ?_, fun i hi j hj => ?_⟩
  · have := chkD
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at this
    exact this k hk
  · obtain ⟨hl, hr⟩ := rows_all i hi
    have := hr j hj
    rw [dot3_eq _ _ _ 100 hl, ← lsum_eq] at this
    exact this

/-! ## The count vectors -/

/-- The four count vectors, scale `2^-40`, zero above index 100. -/
def wX (r : Fin 4) (n : ℕ) : ℝ := ((wL.getD r []).getD (n - 1) 0 : ℝ) / 2 ^ 40

lemma wlen (r : Fin 4) : (wL.getD r []).length = 100 := by
  have h := chkW
  simp only [wL, List.map_cons, List.map_nil, List.cons.injEq] at h
  fin_cases r <;> simp [wL, h]

lemma wX_zero (r : Fin 4) (j : ℕ) (hj : 100 < j) : wX r j = 0 := by
  unfold wX; rw [List.getD_eq_default _ _ (by rw [wlen]; omega)]; simp

lemma wX_ww (a b : ℕ) : ∑ r, wX r a * wX r b = (wwI wL a b : ℝ) / 2 ^ 80 := by
  simp only [wX, wwI, wL, Fin.sum_univ_four, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero, List.getD_cons_succ,
    show ((3 : Fin 4) : ℕ) = 3 from rfl]
  push_cast; ring

/-! ## The low block and the count -/

lemma sum_Icc_fin (f : ℕ → ℝ) : ∑ a ∈ Icc (1 : ℕ) 100, f a = ∑ i : Fin 100, f (i + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1)) 100]
  refine sum_nbij' (fun a => a - 1) (fun i => i + 1) ?_ ?_ ?_ ?_ ?_
  · intro a ha; simp only [mem_Icc, mem_range] at ha ⊢; omega
  · intro i hi; simp only [mem_Icc, mem_range] at hi ⊢; omega
  · intro a ha; simp only [mem_Icc] at ha; omega
  · intro i _; simp
  · intro a ha; simp only [mem_Icc] at ha; congr 1; omega

/-- **The 100 × 100 low block is positive definite**, no hypothesis. -/
theorem lowPD_x3 : LowPD wX := by
  intro y hy
  set x : Fin 100 → ℝ := fun i => y (i + 1)
  set B : Fin 100 → Fin 100 → ℝ := fun i j => Yr (i + 1) (j + 1) + (wwI wL (i + 1) (j + 1) : ℝ) / 2 ^ 80
  have hB : ∀ i j : Fin 100, |B i j - (MX i j : ℝ) / 2 ^ 80| ≤ 1 / 10 ^ 8 := fun i j =>
    entry_err inputs wL i.2 j.2
  have hq := quad_ge_of_certr certX (S := 2 ^ 80) (by positivity) B hB x
  have hc : (0 : ℝ) < ((sigC : ℝ) - (100 : ℕ) * rhoC) / 2 ^ 80 - (100 : ℕ) * (1 / 10 ^ 8) := by
    unfold sigC rhoC; norm_num
  have hpos : 0 < ∑ i, x i ^ 2 := by
    obtain ⟨j, hj, hyj⟩ := hy
    obtain ⟨h1, h2⟩ := mem_Icc.1 hj
    refine sum_pos' (fun i _ => sq_nonneg _) ⟨⟨j - 1, by omega⟩, mem_univ _, ?_⟩
    simp only [x, show j - 1 + 1 = j by omega]; positivity
  -- the form in `Fin` coordinates
  have e : ∑ i ∈ Icc (1 : ℕ) 100, ∑ j ∈ Icc (1 : ℕ) 100, Yr i j * y i * y j +
      ∑ r, (∑ j ∈ Icc (1 : ℕ) 100, wX r j * y j) ^ 2 = ∑ i, ∑ j, x i * B i j * x j := by
    have ew : ∑ r, (∑ j ∈ Icc (1 : ℕ) 100, wX r j * y j) ^ 2 =
        ∑ i ∈ Icc (1 : ℕ) 100, ∑ j ∈ Icc (1 : ℕ) 100, (∑ r, wX r i * wX r j) * y i * y j := by
      simp_rw [sq, sum_mul_sum, sum_mul]
      rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
      exact sum_congr rfl fun r _ => by ring
    rw [ew, ← sum_add_distrib, sum_Icc_fin]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, sum_Icc_fin]
    refine sum_congr rfl fun j _ => ?_
    simp only [B, x, wX_ww]; ring
  rw [e]
  have := mul_pos hc hpos
  linarith

/-- **The count at x = 3 for every `N`, ℕ indices, no hypothesis.** -/
theorem count_x3_nat (N : ℕ) (x : ℕ → ℝ) (hx : ∃ j ∈ Icc (1 : ℕ) N, x j ≠ 0) :
    0 < ∑ j ∈ Icc (1 : ℕ) N, ∑ k ∈ Icc (1 : ℕ) N, oddM aW3 bW3 j k * x j * x k - 4 / 5 * ∑ j ∈ Icc (1 : ℕ) N, x j ^ 2 +
      ∑ r, (∑ j ∈ Icc (1 : ℕ) N, wX r j * x j) ^ 2 :=
  count_nat wX wX_zero lowPD_x3 N x hx

/-- **The count at x = 3 for every `N`, no hypothesis** (the `ℤ` indexing of `WindowSign.OddPD`): with the four vectors
`wX`, `O_N − 4/5 + Σ_r wX_r wX_rᵀ` is positive definite on `{1..N}`, so `O_N − 4/5` has at most four eigenvalues `≤ 0`. -/
theorem count_x3 (N : ℕ) (x : ℤ → ℝ) (hx : ∃ j ∈ pos N, x j ≠ 0) :
    0 < ∑ j ∈ pos N, ∑ k ∈ pos N, oddM aW3 bW3 j k * x j * x k - 4 / 5 * ∑ j ∈ pos N, x j ^ 2 +
      ∑ r, (∑ j ∈ pos N, wX r j.toNat * x j) ^ 2 :=
  count_int wX wX_zero lowPD_x3 N x hx

end ConnesCvS.CountX3Cert
