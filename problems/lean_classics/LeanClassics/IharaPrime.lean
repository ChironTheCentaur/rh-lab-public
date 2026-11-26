import Mathlib

/-!
# Closed cycles by primitive period, and prime cycle classes

Fix a finite type `X` and a relation `r`. A *cycle of length `n`* is `w : Fin n → X` with
`r (w k) (w (k + 1 mod n))` for every `k` (`cyc r n`). Its periodic extension `ext w : ℕ → X`
is a path of `r` and a periodic point of the shift `x ↦ (k ↦ x (k + 1))`. For the
non-backtracking relation on darts these are the closed reduced (tailless) walks of
`IharaZeta.cycleCount`, and a *prime cycle class* of length `d` is a shift orbit of a periodic
extension with minimal period `d` (Ihara 1966, Sunada 1986: closed geodesics up to rotation that are
not powers of a shorter one).

* `card_cyc_eq_sum`: `#(cyc r n) = ∑_{d ∣ n} #(prim r d)` for `n > 0`, `prim r d` the cycles of
  length `d` whose extension has minimal period exactly `d`.
* `card_prim_eq_mul`: `#(prim r d) = d · primeCount r d`, where `primeCount r d` is the number of
  shift orbits of those extensions (each orbit has exactly `d` points).
* `card_cyc_eq_sum_mul`: hence `#(cyc r n) = ∑_{d ∣ n} d · primeCount r d`.
-/

open Finset Function

set_option linter.unusedSectionVars false

noncomputable section

namespace LeanClassics.IharaPrime

variable {X : Type*} [Fintype X] [DecidableEq X] (r : X → X → Prop) [DecidableRel r]

/-- The shift on sequences. -/
def shift (x : ℕ → X) : ℕ → X := fun k => x (k + 1)

lemma iterate_shift (j : ℕ) (x : ℕ → X) : shift^[j] x = fun k => x (k + j) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply, ih]
    funext k
    simp only [shift]
    congr 1

/-- `x` is a path of `r`. -/
def IsPath (x : ℕ → X) : Prop := ∀ k, r (x k) (x (k + 1))

lemma isPath_shift {x : ℕ → X} (hx : IsPath r x) : IsPath r (shift x) := fun k => hx (k + 1)

lemma isPath_iterate {x : ℕ → X} (hx : IsPath r x) (j : ℕ) : IsPath r (shift^[j] x) := by
  rw [iterate_shift]; intro k; simpa [Nat.add_right_comm] using hx (k + j)

/-- Cycles of length `n`. -/
def cyc (n : ℕ) : Finset (Fin n → X) := {w | ∀ k, r (w k) (w (finRotate n k))}

/-- Periodic extension of a sequence of length `n > 0`. -/
def ext {n : ℕ} (w : Fin n → X) (hn : 0 < n) : ℕ → X := fun k => w ⟨k % n, Nat.mod_lt _ hn⟩

/-- The first `n` terms of a sequence. -/
def res (n : ℕ) (x : ℕ → X) : Fin n → X := fun i => x i

lemma periodic_apply {x : ℕ → X} {n : ℕ} (hx : IsPeriodicPt shift n x) (k : ℕ) :
    x (k % n) = x k := by
  have h : ∀ q j, x (j + n * q) = x j := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro j
      have := congrFun (hx.eq.trans rfl) (j + n * q)
      rw [iterate_shift] at this
      simp only at this
      rw [show j + n * (q + 1) = j + n * q + n by ring, this, ih]
  conv_rhs => rw [← Nat.mod_add_div k n]
  exact (h _ _).symm

lemma ext_isPeriodicPt {n : ℕ} (w : Fin n → X) (hn : 0 < n) : IsPeriodicPt shift n (ext w hn) := by
  show shift^[n] (ext w hn) = ext w hn
  rw [iterate_shift]
  funext k
  simp [ext, Nat.add_mod_right]

lemma finRotate_val {n : ℕ} (hn : 0 < n) (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

lemma ext_isPath {n : ℕ} {w : Fin n → X} (hw : w ∈ cyc r n) (hn : 0 < n) : IsPath r (ext w hn) := by
  intro k
  have h := (mem_filter.mp hw).2 ⟨k % n, Nat.mod_lt _ hn⟩
  simp only [ext]
  convert h using 2
  ext
  rw [finRotate_val hn]
  simp [Nat.add_mod]

lemma res_mem_cyc {n : ℕ} (hn : 0 < n) {x : ℕ → X} (hx : IsPath r x) (hp : IsPeriodicPt shift n x) :
    res n x ∈ cyc r n := by
  refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
  simp only [res]
  rw [finRotate_val hn, periodic_apply hp]
  exact hx i

lemma ext_res {n : ℕ} (hn : 0 < n) {x : ℕ → X} (hp : IsPeriodicPt shift n x) :
    ext (res n x) hn = x := by
  funext k; simp [ext, res, periodic_apply hp]

lemma res_ext {n : ℕ} (w : Fin n → X) (hn : 0 < n) : res n (ext w hn) = w := by
  funext i; simp [ext, res, Nat.mod_eq_of_lt i.2]

/-- Cycles of length `d` whose extension has minimal period exactly `d` (primitive cycles). -/
def prim (d : ℕ) : Finset (Fin d → X) :=
  open Classical in (cyc r d).filter fun w => ∃ hd : 0 < d, minimalPeriod shift (ext w hd) = d

lemma card_fiber_eq_card_prim {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    #({w ∈ cyc r n | minimalPeriod shift (ext w hn) = d}) = #(prim r d) := by
  classical
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  refine Finset.card_bij' (fun w _ => res d (ext w hn)) (fun v _ => res n (ext v hd0)) ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨hw, hmin⟩ := mem_filter.mp hw
    have hp : IsPeriodicPt shift d (ext w hn) := hmin ▸ isPeriodicPt_minimalPeriod _ _
    refine mem_filter.mpr ⟨res_mem_cyc r hd0 (ext_isPath r hw hn) hp, hd0, ?_⟩
    rw [ext_res hd0 hp, hmin]
  · intro v hv
    obtain ⟨hv, hd', hmin⟩ := mem_filter.mp hv
    have hp : IsPeriodicPt shift n (ext v hd0) := (ext_isPeriodicPt v hd0).trans_dvd hd
    refine mem_filter.mpr ⟨res_mem_cyc r hn (ext_isPath r hv hd0) hp, ?_⟩
    rw [ext_res hn hp, hmin]
  · intro w hw
    obtain ⟨-, hmin⟩ := mem_filter.mp hw
    have hp : IsPeriodicPt shift d (ext w hn) := hmin ▸ isPeriodicPt_minimalPeriod _ _
    rw [ext_res hd0 hp, res_ext]
  · intro v hv
    have hp : IsPeriodicPt shift n (ext v hd0) := (ext_isPeriodicPt v hd0).trans_dvd hd
    rw [ext_res hn hp, res_ext]

/-- Cycles of length `n` counted by the minimal period of their extension. -/
theorem card_cyc_eq_sum {n : ℕ} (hn : 0 < n) : #(cyc r n) = ∑ d ∈ n.divisors, #(prim r d) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun w => minimalPeriod shift (ext w hn)) (t := n.divisors)]
  · exact Finset.sum_congr rfl fun d hd => card_fiber_eq_card_prim r hn (Nat.dvd_of_mem_divisors hd)
  · intro w _
    exact Nat.mem_divisors.mpr ⟨isPeriodicPt_iff_minimalPeriod_dvd.mp (ext_isPeriodicPt w hn),
      hn.ne'⟩

/-! ### Orbits -/

open Classical

/-- The periodic extensions of the primitive cycles of length `d`. -/
def primSeq (d : ℕ) (hd : 0 < d) : Finset (ℕ → X) := (prim r d).image fun w => ext w hd

/-- The shift orbit of `x`, as a finset (its first `d` iterates). -/
def orbit (d : ℕ) (x : ℕ → X) : Finset (ℕ → X) := (range d).image fun k => shift^[k] x

lemma mem_primSeq {d : ℕ} (hd : 0 < d) {x : ℕ → X} :
    x ∈ primSeq r d hd ↔ IsPath r x ∧ minimalPeriod shift x = d := by
  classical
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := mem_image.mp h
    obtain ⟨hw, hd', hmin⟩ := mem_filter.mp hw
    exact ⟨ext_isPath r hw hd, hmin⟩
  · rintro ⟨hx, hmin⟩
    have hp : IsPeriodicPt shift d x := hmin ▸ isPeriodicPt_minimalPeriod _ _
    refine mem_image.mpr ⟨res d x, mem_filter.mpr ⟨res_mem_cyc r hd hx hp, hd, ?_⟩, ext_res hd hp⟩
    rw [ext_res hd hp, hmin]

lemma iterate_mem_primSeq {d : ℕ} (hd : 0 < d) {x : ℕ → X} (hx : x ∈ primSeq r d hd) (k : ℕ) :
    shift^[k] x ∈ primSeq r d hd := by
  obtain ⟨hpath, hmin⟩ := (mem_primSeq r hd).mp hx
  have hper : x ∈ periodicPts shift := by
    refine minimalPeriod_pos_iff_mem_periodicPts.mp ?_; rw [hmin]; exact hd
  exact (mem_primSeq r hd).mpr ⟨isPath_iterate r hpath k, by
    rw [minimalPeriod_apply_iterate hper, hmin]⟩

lemma card_orbit {d : ℕ} {x : ℕ → X} (hmin : minimalPeriod shift x = d) : #(orbit d x) = d := by
  classical
  rw [orbit, card_image_of_injOn, card_range]
  intro i hi j hj h
  have := iterate_injOn_Iio_minimalPeriod (f := shift) (x := x)
  rw [hmin] at this
  exact this (by simpa using hi) (by simpa using hj) h

lemma orbit_eq_of_mem {d : ℕ} {x y : ℕ → X} (hmin : minimalPeriod shift x = d)
    (hy : y ∈ orbit d x) : orbit d y = orbit d x := by
  classical
  obtain ⟨j, -, rfl⟩ := mem_image.mp hy
  have hsub : orbit d (shift^[j] x) ⊆ orbit d x := by
    intro z hz
    obtain ⟨k, -, rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨(k + j) % d, mem_range.mpr (Nat.mod_lt _ ?_), ?_⟩
    · rcases Nat.eq_zero_or_pos d with h | h
      · rw [h] at hz; simp [orbit] at hz
      · exact h
    · rw [← hmin, iterate_mod_minimalPeriod_eq, iterate_add_apply]
  have hd : minimalPeriod shift (shift^[j] x) = d := by
    by_cases hp : x ∈ periodicPts shift
    · rw [minimalPeriod_apply_iterate hp, hmin]
    · have h0 := minimalPeriod_eq_zero_of_notMem_periodicPts hp
      rw [h0] at hmin
      subst hmin
      simp [orbit] at hy
  exact Finset.eq_of_subset_of_card_le hsub (by rw [card_orbit hmin, card_orbit hd])

lemma self_mem_orbit {d : ℕ} (hd : 0 < d) (x : ℕ → X) : x ∈ orbit d x :=
  mem_image.mpr ⟨0, mem_range.mpr hd, rfl⟩

/-- The number of prime cycle classes of length `d`: shift orbits of primitive extensions. -/
def primeCount (d : ℕ) : ℕ :=
  if hd : 0 < d then #((primSeq r d hd).image (orbit d)) else 0

/-- Every prime class of length `d` has exactly `d` members. -/
theorem card_prim_eq_mul (d : ℕ) : #(prim r d) = d * primeCount r d := by
  classical
  rcases Nat.eq_zero_or_pos d with h0 | hd
  · subst h0
    rw [zero_mul, card_eq_zero, eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨-, hd, -⟩ := mem_filter.mp hw
    exact lt_irrefl 0 hd
  have hinj : Set.InjOn (fun w => ext w hd) (prim r d : Set (Fin d → X)) := by
    intro v _ w _ h
    have := congrArg (res d) h
    simpa [res_ext] using this
  have hcard : #(primSeq r d hd) = #(prim r d) := card_image_of_injOn hinj
  rw [← hcard, primeCount, dif_pos hd, card_eq_sum_card_image (orbit d) (primSeq r d hd)]
  rw [Finset.sum_congr rfl (g := fun _ => d), sum_const, smul_eq_mul, mul_comm]
  intro O hO
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hO
  have hmin := ((mem_primSeq r hd).mp hx).2
  have : ({y ∈ primSeq r d hd | orbit d y = orbit d x}) = orbit d x := by
    ext y
    simp only [mem_filter]
    constructor
    · rintro ⟨-, h⟩
      rw [← h]
      exact self_mem_orbit hd y
    · intro hy
      refine ⟨?_, orbit_eq_of_mem hmin hy⟩
      obtain ⟨k, -, rfl⟩ := mem_image.mp hy
      exact iterate_mem_primSeq r hd hx k
  rw [this, card_orbit hmin]

theorem card_cyc_eq_sum_mul {n : ℕ} (hn : 0 < n) :
    #(cyc r n) = ∑ d ∈ n.divisors, d * primeCount r d := by
  rw [card_cyc_eq_sum r hn]
  exact Finset.sum_congr rfl fun d _ => card_prim_eq_mul r d

end LeanClassics.IharaPrime
