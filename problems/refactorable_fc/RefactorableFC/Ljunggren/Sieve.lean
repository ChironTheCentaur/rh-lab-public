import RefactorableFC.Ljunggren.Pell
import Mathlib.Data.ZMod.Basic

/-!
# Covering congruences for `P n = □` (rung L2)

Luo–Lin, Lemma 3.1: if `n` is odd and `P n` is a perfect square then `n ≡ ±1, ±7 (mod 840)`.
The eleven moduli of the paper are checked by the kernel (`decide +kernel`, no `native_decide`).
-/

namespace RefactorableFC.LjunggrenProof

/-- One step of `(Q, P) ↦ (Q + 2P, Q + P)`, reduced mod `a`. -/
def stp (a : ℕ) (s : ℕ × ℕ) : ℕ × ℕ := ((s.1 + 2 * s.2) % a, (s.1 + s.2) % a)

/-- `(Q n mod a, P n mod a)` computed by iteration. -/
def qp (a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1 % a, 0)
  | n + 1 => stp a (qp a n)

/-- `v` is a square mod `a`. -/
def isSqMod (a v : ℕ) : Bool := (List.range a).any fun t => t * t % a == v

/-- The (prime, period) pairs of Luo–Lin §3. -/
def mods : List (ℕ × ℕ) :=
  [(13, 28), (113, 56), (3, 8), (7, 6), (83, 168), (41, 10), (19, 40), (31, 30), (281, 280),
    (71, 70), (241, 80)]

/-- Residue `r` (mod the period `T`) forces `P` to be a non-square mod `a`. -/
def bad (a T r : ℕ) : Bool := !isSqMod a (qp a (r % T)).2

/-- Every odd residue mod 1680 outside `±1, ±7 (mod 840)` is killed by one modulus. -/
def sieveOK : Bool := (List.range 1680).all fun r =>
  r % 2 == 0 || [1, 7, 833, 839].contains (r % 840) || mods.any fun m => bad m.1 m.2 r

/-- Each period is a period of `(1 + √2) ^ n` mod its prime, is even, and divides 1680. -/
def periodOK : Bool :=
  mods.all fun m => qp m.1 m.2 == (1 % m.1, 0) && 1680 % m.2 == 0 && m.2 % 2 == 0 && 0 < m.1

set_option maxRecDepth 100000 in
theorem sieveOK_eq : sieveOK = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem periodOK_eq : periodOK = true := by decide +kernel

lemma qp_spec (a n : ℕ) : (Q n : ZMod a) = (qp a n).1 ∧ (P n : ZMod a) = (qp a n).2 := by
  induction n with
  | zero => simp [qp, Q_zero, P_zero]
  | succ n ih =>
    have h1 := Q_add_one (n : ℤ)
    have h2 := P_add_one (n : ℤ)
    push_cast at h1 h2 ⊢
    simp only [qp, stp, ZMod.natCast_mod]
    rw [h1, h2]
    push_cast
    rw [ih.1, ih.2]
    exact ⟨rfl, rfl⟩

lemma qp_snd_lt {a : ℕ} (ha : 0 < a) (n : ℕ) : (qp a n).2 < a := by
  cases n with
  | zero => simpa [qp] using ha
  | succ n => exact Nat.mod_lt _ ha

lemma period_mul {a T : ℕ} (hT : qp a T = (1 % a, 0)) (hev : Even T) (j : ℤ) :
    (Q (T * j) : ZMod a) = 1 ∧ (P (T * j) : ZMod a) = 0 := by
  have hQ : (Q T : ZMod a) = 1 := by rw [(qp_spec a T).1, hT]; simp
  have hP : (P T : ZMod a) = 0 := by rw [(qp_spec a T).2, hT]; simp
  have hs : sgn (T : ℤ) = 1 := sgn_even (by exact_mod_cast hev)
  induction j using Int.induction_on with
  | zero => simp [Q_zero, P_zero]
  | succ j ih =>
    rw [mul_add, mul_one, Q_add, P_add]
    push_cast
    rw [ih.1, ih.2, hQ, hP]; simp
  | pred j ih =>
    rw [show (T : ℤ) * (-(j : ℤ) - 1) = T * -j + -T by ring, Q_add, P_add, Q_neg, P_neg, hs]
    push_cast
    rw [ih.1, ih.2, hQ, hP]; simp

/-- `(Q n, P n)` mod `a` depends only on `n` mod a period `T`. -/
lemma QP_mod {a T : ℕ} (hT : qp a T = (1 % a, 0)) (hev : Even T) (hTpos : 0 < T) (n : ℤ) :
    (Q n : ZMod a) = (qp a (n % T).toNat).1 ∧ (P n : ZMod a) = (qp a (n % T).toNat).2 := by
  set r := (n % T).toNat with hr
  have hrz : (r : ℤ) = n % T := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hTpos.ne'))
  have hn : n = (r : ℤ) + T * (n / T) := by rw [hrz]; exact (Int.emod_add_mul_ediv n T).symm
  have h1 := (qp_spec a r).1
  have h2 := (qp_spec a r).2
  constructor
  · rw [hn, Q_add]; push_cast
    rw [(period_mul hT hev _).1, (period_mul hT hev _).2, h1]; ring
  · rw [hn, P_add]; push_cast
    rw [(period_mul hT hev _).1, (period_mul hT hev _).2, h2]; ring

lemma cast_mod {x : ℤ} {a c : ℕ} (h : (x : ZMod a) = (c : ZMod a)) : x % a = (c : ℤ) % a := by
  rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff'] at h; exact h

lemma isSqMod_of {a T : ℕ} (ha : 0 < a) (hT : qp a T = (1 % a, 0)) (hev : Even T)
    (hdvd : T ∣ 1680) {n : ℤ} (hsq : IsSquare (P n)) :
    isSqMod a (qp a ((n % 1680).toNat % T)).2 = true := by
  have : NeZero a := ⟨ha.ne'⟩
  have hTpos : 0 < T := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  set r := (n % 1680).toNat % T with hr
  have hrz : ((r : ℕ) : ℤ) = n % T := by
    rw [hr]; push_cast
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
    exact Int.emod_emod_of_dvd n (by exact_mod_cast hdvd)
  have hn : n = (r : ℤ) + T * (n / T) := by rw [hrz]; exact (Int.emod_add_mul_ediv n T).symm
  have hPn : (P n : ZMod a) = (qp a r).2 := by
    rw [hn, P_add]; push_cast
    rw [(period_mul hT hev _).1, (period_mul hT hev _).2]
    have := (qp_spec a r).2
    push_cast at this
    rw [this]; ring
  obtain ⟨y, hy⟩ := hsq
  have hv := qp_snd_lt ha r
  unfold isSqMod
  rw [List.any_eq_true]
  refine ⟨(y : ZMod a).val, List.mem_range.2 (ZMod.val_lt _), ?_⟩
  rw [beq_iff_eq]
  have h1 : (((y : ZMod a).val * (y : ZMod a).val : ℕ) : ZMod a) = ((qp a r).2 : ZMod a) := by
    push_cast; rw [ZMod.natCast_zmod_val, ← hPn, hy]; push_cast; ring
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rw [h1, Nat.mod_eq_of_lt hv]

/-- Luo–Lin Lemma 3.1. -/
theorem sieve {n : ℤ} (hodd : Odd n) (hsq : IsSquare (P n)) :
    n % 840 = 1 ∨ n % 840 = 7 ∨ n % 840 = 833 ∨ n % 840 = 839 := by
  set r := (n % 1680).toNat with hr
  have hr0 : (r : ℤ) = n % 1680 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have hrlt : r < 1680 := by omega
  have h840 : n % 840 = ((r % 840 : ℕ) : ℤ) := by
    push_cast; rw [hr0]; exact (Int.emod_emod_of_dvd n (by norm_num)).symm
  have hodd' : r % 2 = 1 := by
    rcases hodd with ⟨k, hk⟩; omega
  have hs := sieveOK_eq
  unfold sieveOK at hs
  rw [List.all_eq_true] at hs
  have := hs r (List.mem_range.2 hrlt)
  simp only [Bool.or_eq_true, beq_iff_eq, hodd', List.any_eq_true] at this
  rcases this with (h | h) | ⟨m, hm, hb⟩
  · omega
  · simp only [List.contains_iff_mem, List.mem_cons, List.mem_nil_iff, or_false] at h
    rw [h840]; omega
  · exfalso
    have hp := periodOK_eq
    unfold periodOK at hp
    rw [List.all_eq_true] at hp
    have := hp m hm
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    obtain ⟨⟨⟨hT, hd⟩, he⟩, ha⟩ := this
    have := isSqMod_of ha hT (Nat.even_iff.2 he) (Nat.dvd_of_mod_eq_zero hd) hsq
    rw [← hr] at this
    simp [bad, this] at hb

end RefactorableFC.LjunggrenProof
