import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-!
# Kirkman's theorem on Steiner triple systems

A Steiner triple system on a finite set `P` is a family of 3-element subsets (blocks) such that
every two distinct points lie in exactly one block. One exists on a nonempty `P` if and only if
`|P| ≡ 1` or `3 (mod 6)` (Kirkman 1847): `GraphClassics.Kirkman.kirkman`.

## Proof

Necessity: the blocks through a point split the other points into pairs, so `|P|` is odd, and
the blocks split the `|P| (|P| - 1)` ordered pairs into sets of six.

Sufficiency: a *Steiner function* `f` (symmetric, `f p q ∉ {p, q}` and `f p (f p q) = q` for
`p ≠ q`) gives the system of blocks `{p, q, f p q}`. For `|P| = 6m + 3` this is Bose's
construction on `ℤ/(2m+1) × ℤ/3` from the idempotent quasigroup `x ∘ y = (x + y) / 2`, and for
`|P| = 6m + 7` Skolem's construction on `{∞} ∪ ℤ/(2m+2) × ℤ/3` from the half-idempotent
quasigroup `x ∘ y = τ⁻¹ (x + y)` with `τ z = 2z` for `z ≤ m` and `τ z = 2z + 1` for `z > m`
(`|P| = 1` is the empty system).
-/

open Finset

namespace GraphClassics.Kirkman

variable {P : Type*}

/-- A Steiner triple system: blocks of size `3`, every two distinct points in exactly one. -/
def IsSTS (B : Finset (Finset P)) : Prop :=
  (∀ b ∈ B, #b = 3) ∧ ∀ p q, p ≠ q → ∃! b, b ∈ B ∧ p ∈ b ∧ q ∈ b

/-- **Necessity in Kirkman's theorem.** -/
theorem card_mod_six [Fintype P] [DecidableEq P] [Nonempty P] {B : Finset (Finset P)}
    (hB : IsSTS B) : Fintype.card P % 6 = 1 ∨ Fintype.card P % 6 = 3 := by
  classical
  have hex : ∀ p q, p ≠ q → ∃ b, b ∈ B ∧ p ∈ b ∧ q ∈ b := fun p q h => (hB.2 p q h).exists
  have huniq : ∀ p q, p ≠ q → ∀ b b', (b ∈ B ∧ p ∈ b ∧ q ∈ b) → (b' ∈ B ∧ p ∈ b' ∧ q ∈ b') →
      b = b' := fun p q h b b' hb hb' => (hB.2 p q h).unique hb hb'
  let blk : P → P → Finset P := fun p q => if h : p ≠ q then (hex p q h).choose else ∅
  have hblk : ∀ p q, p ≠ q → blk p q ∈ B ∧ p ∈ blk p q ∧ q ∈ blk p q := fun p q h => by
    simpa [blk, h] using (hex p q h).choose_spec
  have hblk_eq : ∀ p q b, p ≠ q → b ∈ B → p ∈ b → q ∈ b → blk p q = b := fun p q b h hb hp hq =>
    huniq p q h _ _ (hblk p q h) ⟨hb, hp, hq⟩
  set n := Fintype.card P
  -- `n` is odd
  obtain ⟨p⟩ := ‹Nonempty P›
  have hodd : n - 1 = 2 * #(B.filter (p ∈ ·)) := by
    have h1 : #(univ.erase p) = n - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ]
    rw [← h1, card_eq_sum_card_fiberwise (f := blk p) (t := B.filter (p ∈ ·))]
    · rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun b hb => ?_
      rw [mem_filter] at hb
      have : (univ.erase p).filter (fun q => blk p q = b) = b.erase p := by
        ext q
        simp only [mem_filter, mem_erase, mem_univ, and_true]
        constructor
        · rintro ⟨hqp, rfl⟩
          exact ⟨hqp, (hblk p q (Ne.symm hqp)).2.2⟩
        · rintro ⟨hqp, hq⟩
          exact ⟨hqp, hblk_eq p q b (Ne.symm hqp) hb.1 hb.2 hq⟩
      rw [this, card_erase_of_mem hb.2, hB.1 b hb.1]
    · intro q hq
      have hqp := (mem_erase.1 hq).1
      exact mem_filter.2 ⟨(hblk p q (Ne.symm hqp)).1, (hblk p q (Ne.symm hqp)).2.1⟩
  -- the ordered pairs
  have hpairs : n * n - n = 6 * #B := by
    have h1 : #(univ : Finset P).offDiag = n * n - n := by rw [offDiag_card, card_univ]
    rw [← h1, card_eq_sum_card_fiberwise (f := fun pq : P × P => blk pq.1 pq.2) (t := B)]
    · rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun b hb => ?_
      have : (univ : Finset P).offDiag.filter (fun pq => blk pq.1 pq.2 = b) = b.offDiag := by
        ext ⟨q, r⟩
        simp only [mem_filter, mem_offDiag, mem_univ, true_and]
        constructor
        · rintro ⟨hqr, rfl⟩
          exact ⟨(hblk q r hqr).2.1, (hblk q r hqr).2.2, hqr⟩
        · rintro ⟨hq, hr, hqr⟩
          exact ⟨hqr, hblk_eq q r b hqr hb hq hr⟩
      rw [this, offDiag_card, hB.1 b hb]
    · rintro ⟨q, r⟩ hqr
      exact (hblk q r (mem_offDiag.1 hqr).2.2).1
  have hn : 1 ≤ n := Fintype.card_pos
  have hmul : n * (n - 1) % 3 = 0 := by
    rw [Nat.mul_sub, mul_one, hpairs]
    omega
  obtain h | h | h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  · omega
  · omega
  · have h2 : (n - 1) % 3 = 1 := by omega
    rw [Nat.mul_mod, h, h2] at hmul
    norm_num at hmul

/-- A Steiner function gives a Steiner triple system. -/
theorem isSTS_of_steiner [Fintype P] [DecidableEq P] (f : P → P → P)
    (hne : ∀ p q, p ≠ q → f p q ≠ p ∧ f p q ≠ q) (hsymm : ∀ p q, f p q = f q p)
    (hinv : ∀ p q, p ≠ q → f p (f p q) = q) :
    IsSTS ((univ.filter fun pq : P × P => pq.1 ≠ pq.2).image
      fun pq => ({pq.1, pq.2, f pq.1 pq.2} : Finset P)) := by
  have hcard : ∀ p q, p ≠ q → #({p, q, f p q} : Finset P) = 3 := fun p q h =>
    card_eq_three.2 ⟨p, q, f p q, h, (hne p q h).1.symm, (hne p q h).2.symm, rfl⟩
  -- any two distinct points of a block determine it
  have hclosed : ∀ a c, a ≠ c → ∀ u ∈ ({a, c, f a c} : Finset P),
      ∀ v ∈ ({a, c, f a c} : Finset P), u ≠ v → ({u, v, f u v} : Finset P) = {a, c, f a c} := by
    intro a c hac u hu v hv huv
    have hfac : f c (f a c) = a := by rw [hsymm a c]; exact hinv c a hac.symm
    have hmem : f u v ∈ ({a, c, f a c} : Finset P) := by
      simp only [mem_insert, mem_singleton] at hu hv ⊢
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first
        | exact absurd rfl huv
        | (right; right; rfl)
        | (right; right; exact hsymm _ _)
        | (right; left; exact hinv _ _ hac)
        | (right; left; rw [hsymm]; exact hinv _ _ hac)
        | (left; exact hfac)
        | (left; rw [hsymm]; exact hfac)
    refine (eq_of_subset_of_card_le ?_ ?_)
    · intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hu
      · exact hv
      · exact hmem
    · rw [hcard u v huv, hcard a c hac]
  refine ⟨fun b hb => ?_, fun p q hpq => ⟨{p, q, f p q}, ⟨?_, by simp, by simp⟩, ?_⟩⟩
  · obtain ⟨⟨a, c⟩, hac, rfl⟩ := mem_image.1 hb
    exact hcard a c (mem_filter.1 hac).2
  · exact mem_image.2 ⟨(p, q), mem_filter.2 ⟨mem_univ _, hpq⟩, rfl⟩
  · rintro b ⟨hb, hp, hq⟩
    obtain ⟨⟨a, c⟩, hac, rfl⟩ := mem_image.1 hb
    exact (hclosed a c (mem_filter.1 hac).2 p hp q hq hpq).symm

/-- Steiner functions transport along equivalences. -/
theorem exists_steiner_of_equiv {R : Type*} (e : P ≃ R) (f : R → R → R)
    (hne : ∀ p q, p ≠ q → f p q ≠ p ∧ f p q ≠ q) (hsymm : ∀ p q, f p q = f q p)
    (hinv : ∀ p q, p ≠ q → f p (f p q) = q) :
    ∃ g : P → P → P, (∀ p q, p ≠ q → g p q ≠ p ∧ g p q ≠ q) ∧ (∀ p q, g p q = g q p) ∧
      ∀ p q, p ≠ q → g p (g p q) = q := by
  refine ⟨fun p q => e.symm (f (e p) (e q)), fun p q h => ?_, fun p q => ?_, ?_⟩
  · have := hne (e p) (e q) (e.injective.ne h)
    constructor
    · intro h'
      apply this.1
      have := congrArg e h'
      simpa using this
    · intro h'
      apply this.2
      have := congrArg e h'
      simpa using this
  · show e.symm (f (e p) (e q)) = e.symm (f (e q) (e p))
    rw [hsymm]
  · intro p q h
    show e.symm (f (e p) (e (e.symm (f (e p) (e q))))) = q
    rw [Equiv.apply_symm_apply, hinv _ _ (e.injective.ne h), Equiv.symm_apply_apply]

section Bose

variable (m : ℕ)

/-- `m + 1` is a half in `ℤ/(2m+1)`. -/
def half : ZMod (2 * m + 1) := ((m + 1 : ℕ) : ZMod (2 * m + 1))

lemma two_mul_half : 2 * half m = 1 := by
  have h0 : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
  calc 2 * half m = ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) + 1 := by
        simp only [half]; push_cast; ring
    _ = 1 := by rw [h0, zero_add]

/-- Bose's Steiner function on `ℤ/(2m+1) × ℤ/3`. -/
def boseF (p r : ZMod (2 * m + 1) × ZMod 3) : ZMod (2 * m + 1) × ZMod 3 :=
  if p.1 = r.1 then (p.1, -(p.2 + r.2))
  else if p.2 = r.2 then (half m * (p.1 + r.1), p.2 + 1)
  else if r.2 = p.2 + 1 then (2 * r.1 - p.1, p.2) else (2 * p.1 - r.1, r.2)

lemma levels_ne : ∀ i j : ZMod 3, i ≠ j → -(i + j) ≠ i ∧ -(i + j) ≠ j := by decide
lemma levels_cases : ∀ i j : ZMod 3, i ≠ j → j ≠ i + 1 → i = j + 1 := by decide
lemma lsucc : ∀ i : ZMod 3, ¬ i = i + 1 := by decide
lemma lsucc' : ∀ i : ZMod 3, ¬ i + 1 = i := by decide
lemma lsucc2 : ∀ i : ZMod 3, ¬ i = i + 1 + 1 := by decide
lemma lsucc2' : ∀ i : ZMod 3, ¬ i + 1 + 1 = i := by decide
lemma lneg : ∀ i j : ZMod 3, -(i + -(i + j)) = j := by decide

lemma half_cancel {a b : ZMod (2 * m + 1)} (h : 2 * a = 2 * b) : a = b := by
  have := congrArg (half m * ·) h
  rwa [← mul_assoc, ← mul_assoc, mul_comm (half m) 2, two_mul_half, one_mul, one_mul] at this

lemma half_two (a : ZMod (2 * m + 1)) : half m * (2 * a) = a := by
  rw [← mul_assoc, mul_comm (half m) 2, two_mul_half, one_mul]

lemma half_eq {a b : ZMod (2 * m + 1)} (h : half m * (a + b) = a) : b = a := by
  have := congrArg (2 * ·) h
  rw [← mul_assoc, two_mul_half, one_mul] at this
  calc b = (a + b) - a := by ring
    _ = 2 * a - a := by rw [this]
    _ = a := by ring

lemma two_sub_eq {a b : ZMod (2 * m + 1)} (h : 2 * b - a = a) : b = a :=
  half_cancel m (by rw [← sub_add_cancel (2 * b) a, h]; ring)

theorem boseF_spec :
    (∀ p q, p ≠ q → boseF m p q ≠ p ∧ boseF m p q ≠ q) ∧ (∀ p q, boseF m p q = boseF m q p) ∧
      ∀ p q, p ≠ q → boseF m p (boseF m p q) = q := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, i⟩ ⟨y, j⟩ hpq
    by_cases hxy : x = y
    · subst hxy
      have hij : i ≠ j := fun h' => hpq (by rw [h'])
      obtain ⟨h1, h1'⟩ := levels_ne i j hij
      simp only [boseF, ↓reduceIte, ne_eq, Prod.mk.injEq, true_and]
      exact ⟨h1, h1'⟩
    by_cases hij : i = j
    · subst hij
      simp only [boseF, hxy, ↓reduceIte, ne_eq, Prod.mk.injEq, lsucc', and_false,
        not_false_eq_true, and_self]
    by_cases hji : j = i + 1
    · subst hji
      simp only [boseF, hxy, hij, ↓reduceIte, ne_eq, Prod.mk.injEq, and_true,
        and_false, not_false_eq_true]
      exact fun h' => hxy (two_sub_eq m h').symm
    · simp only [boseF, hxy, hij, hji, ↓reduceIte, ne_eq, Prod.mk.injEq]
      exact ⟨fun h' => hij h'.2.symm, fun h' => hxy (two_sub_eq m h'.1)⟩
  · rintro ⟨x, i⟩ ⟨y, j⟩
    by_cases hxy : x = y
    · subst hxy
      simp only [boseF, ↓reduceIte, add_comm i j]
    have hyx : ¬ y = x := fun h' => hxy h'.symm
    by_cases hij : i = j
    · subst hij
      simp only [boseF, hxy, hyx, ↓reduceIte, add_comm x y]
    have hji' : ¬ j = i := fun h' => hij h'.symm
    by_cases hji : j = i + 1
    · subst hji
      simp only [boseF, hxy, hyx, hij, hji', ↓reduceIte, lsucc2]
    · have hi := levels_cases i j hij hji
      subst hi
      simp only [boseF, hxy, hyx, hij, hji', hji, ↓reduceIte]
  · rintro ⟨x, i⟩ ⟨y, j⟩ hpq
    by_cases hxy : x = y
    · subst hxy
      simp only [boseF, ↓reduceIte, Prod.mk.injEq, true_and]
      exact lneg i j
    by_cases hij : i = j
    · subst hij
      have hz : ¬ x = half m * (x + y) := fun h' => hxy (half_eq m h'.symm).symm
      simp only [boseF, hxy, ↓reduceIte, hz, lsucc, Prod.mk.injEq, and_true]
      rw [← mul_assoc, two_mul_half, one_mul]
      ring
    by_cases hji : j = i + 1
    · subst hji
      have hz : ¬ x = 2 * y - x := fun h' => hxy (two_sub_eq m h'.symm).symm
      simp only [boseF, hxy, hij, ↓reduceIte, hz, Prod.mk.injEq, and_true]
      rw [show x + (2 * y - x) = 2 * y by ring, half_two]
    · have hi := levels_cases i j hij hji
      subst hi
      have hz : ¬ x = 2 * x - y := fun h' => hxy (by
        have : y = x := by
          calc y = 2 * x - (2 * x - y) := by ring
            _ = 2 * x - x := by rw [← h']
            _ = x := by ring
        exact this.symm)
      simp only [boseF, hxy, hij, hji, ↓reduceIte, hz,
        Prod.mk.injEq, and_true]
      ring

end Bose

section Skolem

variable (m : ℕ)

local notation "Q" => ZMod (2 * m + 2)

/-- Skolem's doubling map: `τ z = 2z` for `z < m + 1` and `2z + 1` otherwise. -/
def tau (z : Q) : Q := 2 * z + if z.val < m + 1 then 0 else 1

lemma cast_eq_cast {a b : ℕ} (ha : a < 2 * (2 * m + 2)) (hb : b < 2 * m + 2)
    (h : (a : Q) = (b : Q)) : a = b ∨ a = b + (2 * m + 2) := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hb] at h
  by_cases ha' : a < 2 * m + 2
  · rw [Nat.mod_eq_of_lt ha'] at h
    exact Or.inl h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    right; omega

lemma tau_eq (z : Q) : tau m z =
    ((if z.val < m + 1 then 2 * z.val else 2 * z.val - (2 * m + 2) + 1 : ℕ) : Q) := by
  have hz : (z.val : Q) = z := ZMod.natCast_zmod_val z
  have hlt := ZMod.val_lt z
  unfold tau
  split_ifs with h
  · rw [add_zero]; push_cast; rw [hz]
  · have h0 : ((2 * m + 2 : ℕ) : Q) = 0 := ZMod.natCast_self _
    have e : (2 * z.val + 1 : ℕ) = (2 * z.val - (2 * m + 2) + 1) + (2 * m + 2) := by omega
    have := congrArg (fun n : ℕ => (n : Q)) e
    rw [Nat.cast_add (2 * z.val - (2 * m + 2) + 1), h0, add_zero] at this
    rw [← this]; push_cast; rw [hz]

lemma tau_lt (z : Q) : (if z.val < m + 1 then 2 * z.val else 2 * z.val - (2 * m + 2) + 1) <
    2 * m + 2 := by
  have := ZMod.val_lt z
  split_ifs <;> omega

lemma tau_injective : Function.Injective (tau m) := by
  intro z z' h
  rw [tau_eq, tau_eq] at h
  have hz := ZMod.val_lt z
  have hz' := ZMod.val_lt z'
  rcases cast_eq_cast m (by have := tau_lt m z; omega) (tau_lt m z') h with h' | h'
  · apply ZMod.val_injective
    split_ifs at h' <;> omega
  · have := tau_lt m z
    omega

/-- The inverse of `τ`. -/
noncomputable def tauInv : Q ≃ Q :=
  (Equiv.ofBijective (tau m) (Finite.injective_iff_bijective.1 (tau_injective m))).symm

lemma tau_tauInv (s : Q) : tau m (tauInv m s) = s :=
  (Equiv.ofBijective (tau m) _).apply_symm_apply s

lemma tauInv_tau (z : Q) : tauInv m (tau m z) = z :=
  (Equiv.ofBijective (tau m) _).symm_apply_apply z

/-- `k = m + 1` as an element of `ℤ/2k`. -/
def kk : Q := ((m + 1 : ℕ) : Q)

lemma two_kk : 2 * kk m = 0 := by
  have h0 : ((2 * m + 2 : ℕ) : Q) = 0 := ZMod.natCast_self _
  rw [← h0, kk]; push_cast; ring

lemma kk_ne : kk m ≠ 0 := by
  intro h
  have := congrArg ZMod.val h
  rw [kk, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at this
  omega

lemma val_add_kk {y : Q} (hy : y.val < m + 1) : (y + kk m).val = y.val + (m + 1) := by
  have : y + kk m = ((y.val + (m + 1) : ℕ) : Q) := by
    rw [kk]; push_cast; rw [ZMod.natCast_zmod_val]
  rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

lemma val_sub_kk {y : Q} (hy : m + 1 ≤ y.val) : (y - kk m).val = y.val - (m + 1) := by
  have : y - kk m = ((y.val - (m + 1) : ℕ) : Q) := by
    rw [kk, Nat.cast_sub hy, ZMod.natCast_zmod_val]
  have := ZMod.val_lt y
  rw [‹y - kk m = _›, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

lemma tau_lo {z : Q} (hz : z.val < m + 1) : tau m z = 2 * z := by
  simp [tau, hz]

/-- If `2x = τ y` with `x ≠ y`, then `y < k` and `x = y + k`. -/
lemma two_eq_tau {x y : Q} (h : 2 * x = tau m y) (hxy : x ≠ y) :
    y.val < m + 1 ∧ x = y + kk m ∧ m + 1 ≤ x.val := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  rw [tau_eq, show (2 : Q) * x = ((2 * x.val : ℕ) : Q) by
    push_cast; rw [ZMod.natCast_zmod_val]] at h
  rcases cast_eq_cast m (by omega) (tau_lt m y) h with h' | h'
  · split_ifs at h' with hy'
    · exact absurd (ZMod.val_injective _ (by omega : x.val = y.val)) hxy
    · omega
  · split_ifs at h' with hy'
    · refine ⟨hy', ZMod.val_injective _ ?_, by omega⟩
      rw [val_add_kk m hy']
      omega
    · omega

/-- The partner of a point on the blocks through `∞`. -/
def partner (p : Q × ZMod 3) : Q × ZMod 3 :=
  if p.1.val < m + 1 then (p.1 + kk m, p.2 - 1) else (p.1 - kk m, p.2 + 1)

lemma partner_partner (p : Q × ZMod 3) : partner m (partner m p) = p := by
  obtain ⟨y, j⟩ := p
  by_cases hy : y.val < m + 1
  · have : ¬ (y + kk m).val < m + 1 := by rw [val_add_kk m hy]; omega
    simp [partner, hy, this]
  · have : (y - kk m).val < m + 1 := by
      rw [val_sub_kk m (by omega)]; have := ZMod.val_lt y; omega
    simp [partner, hy, this]

/-- The third point for `(x, i)` and `(y, i + 1)`. -/
noncomputable def gS (x : Q) (i : ZMod 3) (y : Q) : Option (Q × ZMod 3) :=
  if 2 * x = tau m y then (if x = y then some (x, i + 2) else none) else some (tau m y - x, i)

/-- Skolem's Steiner function on `{∞} ∪ ℤ/2k × ℤ/3`. -/
noncomputable def skolemF : Option (Q × ZMod 3) → Option (Q × ZMod 3) → Option (Q × ZMod 3)
  | none, none => none
  | none, some q => some (partner m q)
  | some p, none => some (partner m p)
  | some (x, i), some (y, j) =>
    if i = j then (if x = y then some (x, i) else some (tauInv m (x + y), i + 1))
    else if j = i + 1 then gS m x i y else gS m y j x

lemma z3_facts : ∀ i : ZMod 3, ¬ i = i + 1 ∧ ¬ i + 1 = i ∧ ¬ i = i + 2 ∧ ¬ i + 2 = i ∧
    ¬ i + 2 = i + 1 ∧ ¬ i + 1 = i + 2 ∧ i + 2 + 2 = i + 1 ∧ ¬ i = i - 1 ∧ ¬ i - 1 = i ∧
    ¬ i - 1 = i + 1 ∧ ¬ i + 1 = i - 1 ∧ i + 1 + 2 = i ∧ ¬ i + 1 = i + 1 + 1 := by decide

lemma lo_partner {x : Q} (hx : x.val < m + 1) : 2 * (x + kk m) = tau m x := by
  rw [tau_lo m hx, mul_add, two_kk, add_zero]

lemma hi_partner {x : Q} (hx : ¬ x.val < m + 1) : 2 * x = tau m (x - kk m) := by
  have : (x - kk m).val < m + 1 := by
    rw [val_sub_kk m (by omega)]; have := ZMod.val_lt x; omega
  rw [tau_lo m this, mul_sub, two_kk, sub_zero]

lemma add_kk_ne (x : Q) : x + kk m ≠ x := fun h => kk_ne m (by
  have := congrArg (· - x) h; simpa using this)

lemma sub_kk_ne (x : Q) : x ≠ x - kk m := fun h => kk_ne m (by
  have := congrArg (x - ·) h; exact (by simpa using this : 0 = kk m).symm)

lemma skolemF_partner (p : Q × ZMod 3) : skolemF m (some p) (some (partner m p)) = none := by
  obtain ⟨x, i⟩ := p
  obtain ⟨f1, f2, -, -, -, -, -, f8, f9, f10, f11, -, -⟩ := z3_facts i
  by_cases hx : x.val < m + 1
  · simp only [skolemF, partner, hx, ↓reduceIte, f8, f10, gS, lo_partner m hx, add_kk_ne]
  · simp only [skolemF, partner, hx, ↓reduceIte, f1, gS, hi_partner m hx, sub_kk_ne]

theorem skolemF_spec :
    (∀ p q, p ≠ q → skolemF m p q ≠ p ∧ skolemF m p q ≠ q) ∧
      (∀ p q, skolemF m p q = skolemF m q p) ∧ ∀ p q, p ≠ q → skolemF m p (skolemF m p q) = q := by
  have hpart : ∀ p : Q × ZMod 3, partner m p ≠ p := by
    rintro ⟨x, i⟩
    obtain ⟨-, f2, -, -, -, -, -, -, f9, -, -, -, -⟩ := z3_facts i
    unfold partner
    split_ifs <;> simp [f2, f9]
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | p) (_ | q) hpq
    · exact absurd rfl hpq
    · exact ⟨by simp [skolemF], fun h => hpart q (Option.some_injective _ h)⟩
    · exact ⟨fun h => hpart p (Option.some_injective _ h), by simp [skolemF]⟩
    obtain ⟨x, i⟩ := p
    obtain ⟨y, j⟩ := q
    obtain ⟨f1, f2, f3, f4, f5, f6, -, -, -, -, -, -, -⟩ := z3_facts i
    by_cases hij : i = j
    · subst hij
      have hxy : x ≠ y := fun h => hpq (by rw [h])
      simp [skolemF, hxy, f2]
    by_cases hji : j = i + 1
    · subst hji
      simp only [skolemF, hij, ↓reduceIte, gS]
      split_ifs with h1 h2
      · simp [f4, f5]
      · simp
      · simp only [ne_eq, Option.some.injEq, Prod.mk.injEq, f1, and_false, not_false_eq_true,
          and_true]
        intro h; apply h1
        calc 2 * x = (tau m y - x) + x := by rw [h]; exact two_mul x
          _ = tau m y := sub_add_cancel _ _
    · have hi : i = j + 1 := levels_cases i j hij hji
      subst hi
      obtain ⟨g1, g2, g3, g4, g5, g6, -, -, -, -, -, -, -⟩ := z3_facts j
      simp only [skolemF, hij, hji, ↓reduceIte, gS]
      split_ifs with h1 h2
      · simp [g4, g5, h2]
      · simp
      · simp only [ne_eq, Option.some.injEq, Prod.mk.injEq, g1, and_false, not_false_eq_true,
          and_true, true_and]
        intro h; apply h1
        calc 2 * y = (tau m x - y) + y := by rw [h]; exact two_mul y
          _ = tau m x := sub_add_cancel _ _
  · rintro (_ | p) (_ | q)
    · rfl
    · rfl
    · rfl
    obtain ⟨x, i⟩ := p
    obtain ⟨y, j⟩ := q
    by_cases hij : i = j
    · subst hij
      by_cases hxy : x = y
      · subst hxy; rfl
      · have hyx : ¬ y = x := fun h => hxy h.symm
        simp only [skolemF, hxy, hyx, ↓reduceIte, add_comm x y]
    have hji' : ¬ j = i := fun h => hij h.symm
    by_cases hji : j = i + 1
    · subst hji
      obtain ⟨f1, -, -, -, -, -, -, -, -, -, -, f12, f13⟩ := z3_facts i
      simp only [skolemF, hij, hji', ↓reduceIte]
      have : ¬ i = i + 1 + 1 := by
        have := (z3_facts i).2.2.1; rwa [show i + 2 = i + 1 + 1 by ring] at this
      simp [this]
    · have hi : i = j + 1 := levels_cases i j hij hji
      subst hi
      simp only [skolemF, hij, hji', hji, ↓reduceIte]
  · rintro (_ | p) (_ | q) hpq
    · exact absurd rfl hpq
    · simp only [skolemF, partner_partner]
    · simp only [skolemF]; exact skolemF_partner m p
    obtain ⟨x, i⟩ := p
    obtain ⟨y, j⟩ := q
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, -, -, -, -, -, -⟩ := z3_facts i
    by_cases hij : i = j
    · subst hij
      have hxy : x ≠ y := fun h => hpq (by rw [h])
      have hz : tau m (tauInv m (x + y)) = x + y := tau_tauInv m _
      have hne : ¬ 2 * x = x + y := by
        intro h; exact hxy (add_left_cancel ((two_mul x).symm.trans h))
      simp only [skolemF, hxy, ↓reduceIte, f1, gS, hz, hne, add_sub_cancel_left]
    by_cases hji : j = i + 1
    · subst hji
      by_cases h1 : 2 * x = tau m y
      · by_cases h2 : x = y
        · subst h2
          simp only [skolemF, hij, ↓reduceIte, gS, h1, f3, f5, f7]
        · obtain ⟨-, hx, hxk⟩ := two_eq_tau m h1 h2
          have hlo : ¬ x.val < m + 1 := by omega
          simp only [skolemF, hij, ↓reduceIte, gS, h1, h2]
          simp only [partner, hlo, ↓reduceIte]
          rw [hx, add_sub_cancel_right]
      · have hb : ¬ x = tau m y - x := by
          intro h; apply h1
          calc 2 * x = (tau m y - x) + x := by rw [← h]; exact two_mul x
            _ = tau m y := sub_add_cancel _ _
        simp only [skolemF, hij, ↓reduceIte, gS, h1, hb, add_sub_cancel, tauInv_tau]
    · have hi : i = j + 1 := levels_cases i j hij hji
      subst hi
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ := z3_facts j
      have hjj : j + 2 = j + 1 + 1 := by ring
      by_cases h1 : 2 * y = tau m x
      · by_cases h2 : y = x
        · subst h2
          simp only [skolemF, hij, hji, ↓reduceIte, gS, h1, hjj]
          simp only [← hjj, g12, g6, ↓reduceIte]
        · obtain ⟨hx, hy, -⟩ := two_eq_tau m h1 h2
          simp only [skolemF, hij, hji, ↓reduceIte, gS, h1, h2]
          simp only [partner, hx, ↓reduceIte, add_sub_cancel_right]
          rw [hy]
      · have hb : ¬ 2 * (tau m x - y) = tau m x := by
          intro h; apply h1
          calc 2 * y = 2 * tau m x - 2 * (tau m x - y) := by ring
            _ = tau m x := by rw [h]; ring
        simp only [skolemF, hij, hji, ↓reduceIte, gS, h1, hb, sub_sub_cancel]

end Skolem

/-- **Kirkman's theorem.** A nonempty finite set carries a Steiner triple system if and only if
its size is `1` or `3 (mod 6)`. -/
theorem kirkman [Fintype P] [DecidableEq P] [Nonempty P] :
    (∃ B : Finset (Finset P), IsSTS B) ↔ Fintype.card P % 6 = 1 ∨ Fintype.card P % 6 = 3 := by
  refine ⟨fun ⟨B, hB⟩ => card_mod_six hB, fun h => ?_⟩
  suffices ∃ g : P → P → P, (∀ p q, p ≠ q → g p q ≠ p ∧ g p q ≠ q) ∧ (∀ p q, g p q = g q p) ∧
      ∀ p q, p ≠ q → g p (g p q) = q by
    obtain ⟨g, h1, h2, h3⟩ := this
    exact ⟨_, isSTS_of_steiner g h1 h2 h3⟩
  rcases h with h | h
  · obtain ⟨k, hk⟩ : ∃ k, Fintype.card P = 6 * k + 1 := ⟨Fintype.card P / 6, by omega⟩
    rcases k with _ | m
    · refine ⟨fun p _ => p, fun p q hpq => absurd (Fintype.card_le_one_iff.1 (by omega) p q) hpq,
        fun _ _ => Fintype.card_le_one_iff.1 (by omega) _ _, fun p q hpq => ?_⟩
      exact absurd (Fintype.card_le_one_iff.1 (by omega) p q) hpq
    · have e : P ≃ Option (ZMod (2 * m + 2) × ZMod 3) := Fintype.equivOfCardEq (by
        rw [hk, Fintype.card_option, Fintype.card_prod, ZMod.card, ZMod.card]; ring)
      obtain ⟨h1, h2, h3⟩ := skolemF_spec m
      exact exists_steiner_of_equiv e _ h1 h2 h3
  · obtain ⟨m, hm⟩ : ∃ m, Fintype.card P = 6 * m + 3 := ⟨Fintype.card P / 6, by omega⟩
    have e : P ≃ ZMod (2 * m + 1) × ZMod 3 := Fintype.equivOfCardEq (by
      rw [hm, Fintype.card_prod, ZMod.card, ZMod.card]; ring)
    obtain ⟨h1, h2, h3⟩ := boseF_spec m
    exact exists_steiner_of_equiv e _ h1 h2 h3

end GraphClassics.Kirkman
