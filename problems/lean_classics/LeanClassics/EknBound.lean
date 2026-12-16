import Mathlib

/-!
# EKN exponent-8 bound step (rh-lab problems/ekn_rerun)

The search in `problems/ekn_rerun/partb` uses one inequality chain to decide which discriminants it must test:

* (group theory, proved here) a finite commutative group `G` with `g ^ 8 = 1` for all `g` has
  `|G| ≤ |G[2]| * |(2G)[2]|^2`, where `G[2]` is the kernel and `2G` the image of squaring;
* (genus theory and Rédei, NOT proved here) for `Cl(D)` with `k` prime discriminant factors, `|G[2]| = 2^(k-1)` and
  `|(2G)[2]| = 2^(k-1-s)` with `s` the rank of the Rédei matrix; these enter as hypotheses `hgenus`, `hredei`;
* (EKN Lemma 3 = Tatuzawa, NOT proved here; it holds under H(7/8)) `h(D) > low |D|` for `|D| > e^11.2`, entering as
  the hypothesis `hlow`;
* (analysis, proved here) `low x = 0.655/(π e) * √x / log x` is increasing on `[e^2, ∞)`, and a rational certificate
  gives `low B ≥ 2^m`; together, `|D| < B`.

The table of `B` values with their certificates is `LeanClassics.EknBoundTable` (generated).
-/

namespace EknBound

open Real

section Group

/-- Squaring on a commutative group. -/
abbrev sqHom (G : Type*) [CommGroup G] : G →* G := powMonoidHom 2

/-- `G[2]`: the elements of order dividing 2. -/
abbrev tors2 (G : Type*) [CommGroup G] : Subgroup G := (sqHom G).ker

/-- `2G`: the squares. -/
abbrev twoG (G : Type*) [CommGroup G] : Subgroup G := (sqHom G).range

variable {G : Type*} [CommGroup G] [Finite G]

private theorem card_ker_mul_card_range {A B : Type*} [Group A] [Group B] (f : A →* B) :
    Nat.card f.ker * Nat.card f.range = Nat.card A := by
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv,
    ← Subgroup.index_eq_card, Subgroup.card_mul_index]

/-- A finite commutative group of exponent dividing 8 has order at most `|G[2]| * |(2G)[2]|^2`. -/
theorem card_le_of_pow_eight (h8 : ∀ g : G, g ^ 8 = 1) :
    Nat.card G ≤ Nat.card (tors2 G) * Nat.card (tors2 (twoG G)) ^ 2 := by
  have e1 := card_ker_mul_card_range (sqHom G)
  have e2 := card_ker_mul_card_range (sqHom (twoG G))
  have hle : (sqHom (twoG G)).range ≤ (sqHom (twoG G)).ker := by
    rintro y ⟨x, rfl⟩
    obtain ⟨g, hg⟩ := MonoidHom.mem_range.mp x.2
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    have h' : ((g ^ 2) ^ 2) ^ 2 = g ^ 8 := by
      rw [← pow_mul, ← pow_mul] <;> norm_num
    have hx : ((x : G) ^ 2) ^ 2 = 1 := by
      rw [← hg]
      simp only [sqHom, powMonoidHom_apply]
      rw [h']
      exact h8 g
    simpa [sqHom, powMonoidHom_apply] using hx
  have hc : Nat.card (sqHom (twoG G)).range ≤ Nat.card (sqHom (twoG G)).ker :=
    Subgroup.card_le_of_le hle
  calc Nat.card G = Nat.card (tors2 G) * Nat.card (twoG G) := e1.symm
    _ = Nat.card (tors2 G) * (Nat.card (tors2 (twoG G)) * Nat.card (sqHom (twoG G)).range) := by
        rw [e2]
    _ ≤ Nat.card (tors2 G) * (Nat.card (tors2 (twoG G)) * Nat.card (tors2 (twoG G))) := by
        gcongr
    _ = Nat.card (tors2 G) * Nat.card (tors2 (twoG G)) ^ 2 := by ring

/-- The same bound written with the 2-rank `a` and the 4-rank `b`: `|G| ≤ 2^(a + 2b)`. -/
theorem card_le_two_pow (h8 : ∀ g : G, g ^ 8 = 1) {a b : ℕ}
    (ha : Nat.card (tors2 G) = 2 ^ a) (hb : Nat.card (tors2 (twoG G)) = 2 ^ b) :
    Nat.card G ≤ 2 ^ (a + 2 * b) := by
  have h := card_le_of_pow_eight h8
  rw [ha, hb] at h
  calc Nat.card G ≤ 2 ^ a * (2 ^ b) ^ 2 := h
    _ = 2 ^ (a + 2 * b) := by rw [← pow_mul, ← pow_add, mul_comm b 2]

/-- With the 2-rank `k-1` (genus theory) and the 4-rank `k-1-s` (Rédei, `s` = rank of the Rédei matrix):
`|G| ≤ 2^(s + 3(k-1-s))`, the exponent `m` of the search's table lookup. -/
theorem card_le_redei (h8 : ∀ g : G, g ^ 8 = 1) {k s : ℕ} (hs : s ≤ k - 1)
    (hgenus : Nat.card (tors2 G) = 2 ^ (k - 1)) (hredei : Nat.card (tors2 (twoG G)) = 2 ^ (k - 1 - s)) :
    Nat.card G ≤ 2 ^ (s + 3 * (k - 1 - s)) := by
  have h := card_le_two_pow h8 hgenus hredei
  have : k - 1 + 2 * (k - 1 - s) = s + 3 * (k - 1 - s) := by omega
  rwa [this] at h

end Group

section Analysis

/-- EKN Lemma 3's lower bound for the class number: `0.655/(π e) * √x / log x`. -/
noncomputable def low (x : ℝ) : ℝ := 0.655 / (π * exp 1) * (√x / log x)

theorem exp_two_le_eight : exp 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have h2 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
  rw [h2]
  nlinarith [exp_pos 1]

/-- `√x / log x` is increasing on `[e^2, ∞)`. -/
theorem sqrt_div_log_mono {x y : ℝ} (hx : exp 2 ≤ x) (hxy : x ≤ y) :
    √x / log x ≤ √y / log y := by
  have x0 : 0 < x := lt_of_lt_of_le (exp_pos 2) hx
  have y0 : 0 < y := lt_of_lt_of_le x0 hxy
  have hu : 2 ≤ log x := by
    rw [← log_exp 2]; exact log_le_log (exp_pos 2) hx
  have huv : log x ≤ log y := log_le_log x0 hxy
  have sx : √x = exp (log x / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos x0]; congr 1; ring
  have sy : √y = exp (log y / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos y0]; congr 1; ring
  set u := log x
  set v := log y
  rw [sx, sy, div_le_div_iff₀ (by linarith) (by linarith)]
  have hev : exp (v / 2) = exp (u / 2) * exp ((v - u) / 2) := by
    rw [← exp_add]; congr 1; ring
  have h1 : (v - u) / 2 + 1 ≤ exp ((v - u) / 2) := add_one_le_exp _
  have hE : 0 < exp (u / 2) := exp_pos _
  have hu0 : 0 ≤ u := by linarith
  have h2 : exp (u / 2) * ((v - u) / 2 + 1) * u ≤ exp (u / 2) * exp ((v - u) / 2) * u := by
    gcongr
  have h3 : v ≤ ((v - u) / 2 + 1) * u := by nlinarith
  have h4 : exp (u / 2) * v ≤ exp (u / 2) * ((v - u) / 2 + 1) * u := by
    calc exp (u / 2) * v ≤ exp (u / 2) * (((v - u) / 2 + 1) * u) := by gcongr
      _ = exp (u / 2) * ((v - u) / 2 + 1) * u := by ring
  rw [hev]
  linarith

theorem low_mono {x y : ℝ} (hx : exp 2 ≤ x) (hxy : x ≤ y) : low x ≤ low y := by
  unfold low
  have : 0 ≤ 0.655 / (π * exp 1) := by positivity
  exact mul_le_mul_of_nonneg_left (sqrt_div_log_mono hx hxy) this

/-- If `low n < h ≤ 2^m ≤ low B` with `B ≥ e^2`, then `n < B`. -/
theorem lt_of_low {n B h : ℝ} {m : ℕ} (hB : exp 2 ≤ B) (hlow : low n < h) (hh : h ≤ 2 ^ m)
    (hcert : (2 : ℝ) ^ m ≤ low B) : n < B := by
  by_contra hc
  push_neg at hc
  have := low_mono hB hc
  linarith

/-- Rational certificate: `w^2 ≤ B`, `B ≤ 2^j * s^16` (`s > 0`), and
`0.655 * w ≥ 2^m * (j * 0.6931471808 + 16 * (s - 1)) * 3.1416 * 2.7182818286` give `2^m ≤ low B`. -/
theorem low_ge_of_cert {B w s : ℝ} {m j : ℕ} (hw0 : 0 < w) (hw : w ^ 2 ≤ B) (hs0 : 0 < s)
    (hj : B ≤ 2 ^ j * s ^ 16) (hlogpos : 1 < B)
    (hcert : (2 : ℝ) ^ m * ((j : ℝ) * 0.6931471808 + 16 * (s - 1)) * 3.1416 * 2.7182818286 ≤ 0.655 * w) :
    (2 : ℝ) ^ m ≤ low B := by
  have B0 : 0 < B := by linarith
  have hlB : 0 < log B := log_pos hlogpos
  -- log B ≤ L
  have hL : log B ≤ (j : ℝ) * 0.6931471808 + 16 * (s - 1) := by
    have h1 : log B ≤ log (2 ^ j * s ^ 16) := log_le_log B0 hj
    rw [log_mul (by positivity) (pow_ne_zero _ hs0.ne'), log_pow, log_pow] at h1
    have h2 : log 2 < 0.6931471808 := Real.log_two_lt_d9
    have h3 : log s ≤ s - 1 := log_le_sub_one_of_pos hs0
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    push_cast at h1
    nlinarith
  have hsq : w ≤ √B := by
    rw [show w = √(w ^ 2) from (sqrt_sq hw0.le).symm]; exact sqrt_le_sqrt hw
  have hpi : π < 3.1416 := Real.pi_lt_d4
  have he : exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpe : π * exp 1 ≤ 3.1416 * 2.7182818286 := by
    have := Real.pi_pos; have := exp_pos 1; nlinarith
  have hpi' : π ≤ 3.1416 := hpi.le
  have he' : exp 1 ≤ 2.7182818286 := he.le
  have hlB0 : 0 ≤ log B := hlB.le
  unfold low
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  have hm : (0 : ℝ) < 2 ^ m := by positivity
  calc (2 : ℝ) ^ m * (π * exp 1 * log B)
      ≤ 2 ^ m * (3.1416 * 2.7182818286 * ((j : ℝ) * 0.6931471808 + 16 * (s - 1))) := by
        gcongr
    _ = 2 ^ m * ((j : ℝ) * 0.6931471808 + 16 * (s - 1)) * 3.1416 * 2.7182818286 := by ring
    _ ≤ 0.655 * w := hcert
    _ ≤ 0.655 * √B := by gcongr

/-- **EKN bound step.** `G` finite commutative of exponent dividing 8 (the class group of `D`), with 2-rank `k-1`
(genus theory) and 4-rank `k-1-s` (Rédei); `hlow` is EKN Lemma 3 at `n = |D|` (a hypothesis: it holds under H(7/8)
for `n > e^11.2`); `hcert` is the table entry for `m = s + 3(k-1-s)` (see `EknBoundTable`), `B ≥ e^2`.  Then `n < B`. -/
theorem ekn_bound_step {G : Type*} [CommGroup G] [Finite G] (h8 : ∀ g : G, g ^ 8 = 1) {k s : ℕ}
    (hs : s ≤ k - 1) (hgenus : Nat.card (tors2 G) = 2 ^ (k - 1))
    (hredei : Nat.card (tors2 (twoG G)) = 2 ^ (k - 1 - s))
    {n B : ℝ} (hB : exp 2 ≤ B) (hlow : low n < Nat.card G)
    (hcert : (2 : ℝ) ^ (s + 3 * (k - 1 - s)) ≤ low B) : n < B := by
  have h := card_le_redei h8 hs hgenus hredei
  have h' : (Nat.card G : ℝ) ≤ 2 ^ (s + 3 * (k - 1 - s)) := by exact_mod_cast h
  exact lt_of_low hB hlow h' hcert

end Analysis

end EknBound
