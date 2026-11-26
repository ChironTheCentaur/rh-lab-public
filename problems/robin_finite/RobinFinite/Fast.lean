import RobinFinite.FastCore
import Robin1984.Finite.FiniteComplete

/-!
# Feeding fast blocks to Robin1984's row checks

A row's first-layer products over the primes up to its cut `c` are Robin1984's 105
trial-division blocks below `70850` times our fast blocks on `[70850, c + 1)`.
-/

namespace RobinFinite

open Robin1984

/-- Robin1984's 105 blocks cover `[0, 70850)`. -/
theorem old_cover : RobinPrimeBlocksCover 0 70850 robinFiniteRow35Blocks := by
  decide +kernel

theorem old_prefix (f : Nat → Nat) (v : RobinPrimeProductBlock → Nat)
    (hv : ∀ b, b ∈ robinFiniteRow35Blocks → robinPrimeBlockProduct b.start b.count f = v b) :
    robinPrimeBlockProduct 0 70850 f = (robinFiniteRow35Blocks.map v).prod := by
  have h := old_cover.product f v hv
  simpa [robinPrimeBlockProduct] using h

/-- First-layer prime products up to `c` from Robin1984's blocks followed by fast blocks. -/
theorem prefix_product {K G c : Nat} {bs : List RobinPrimeProductBlock}
    (hG : G = K.factorial)
    (hCover : RobinPrimeBlocksCover 70850 (c + 1) bs)
    (hChecks : ∀ b, b ∈ bs → FastBlockChecks K G b) :
    (Nat.primesLE c).prod (fun p => p ^ 2 - 1) =
        (robinFiniteRow35Blocks.map RobinPrimeProductBlock.numerator).prod *
          (bs.map RobinPrimeProductBlock.numerator).prod ∧
    (Nat.primesLE c).prod (fun p => p * (p - 1)) =
        (robinFiniteRow35Blocks.map RobinPrimeProductBlock.denominator).prod *
          (bs.map RobinPrimeProductBlock.denominator).prod ∧
    (Nat.primesLE c).prod (fun p => p) =
        (robinFiniteRow35Blocks.map RobinPrimeProductBlock.baseProduct).prod *
          (bs.map RobinPrimeProductBlock.baseProduct).prod := by
  have hOld := robinFiniteRow35Blocks_checks
  refine ⟨?_, ?_, ?_⟩
  · rw [← robinPrimeBlockProduct_eq_primesLE,
      hCover.product _ _ (fun b hb => ((hChecks b hb).values hG).1),
      old_prefix _ _ (fun b hb => (hOld b hb).numerator_eq)]
  · rw [← robinPrimeBlockProduct_eq_primesLE,
      hCover.product _ _ (fun b hb => ((hChecks b hb).values hG).2.1),
      old_prefix _ _ (fun b hb => (hOld b hb).denominator_eq)]
  · rw [← robinPrimeBlockProduct_eq_primesLE,
      hCover.product _ _ (fun b hb => ((hChecks b hb).values hG).2.2),
      old_prefix _ _ (fun b hb => (hOld b hb).baseProduct_eq)]

theorem productChecks_of_fast {K G c : Nat} {tail : List Nat} {r : RobinFiniteRow}
    {bs : List RobinPrimeProductBlock}
    (hG : G = K.factorial)
    (hChecks : ∀ b, b ∈ bs → FastBlockChecks K G b)
    (hCuts : r.cuts = c :: tail)
    (hCover : RobinPrimeBlocksCover 70850 (c + 1) bs)
    (h : RobinReducedProductChecks r tail
      ((robinFiniteRow35Blocks.map RobinPrimeProductBlock.numerator).prod *
          (bs.map RobinPrimeProductBlock.numerator).prod)
      ((robinFiniteRow35Blocks.map RobinPrimeProductBlock.denominator).prod *
          (bs.map RobinPrimeProductBlock.denominator).prod)
      ((robinFiniteRow35Blocks.map RobinPrimeProductBlock.baseProduct).prod *
          (bs.map RobinPrimeProductBlock.baseProduct).prod)) :
    RobinFiniteProductChecks r := by
  obtain ⟨h1, h2, h3⟩ := prefix_product hG hCover hChecks
  exact RobinFiniteProductChecks.of_first_layer_products hCuts h1 h2 h3 h

/-- `RobinReducedProductChecks` with the higher layers computed by `wilsonBox`. -/
def RobinReducedProductChecksW (r : RobinFiniteRow) (tail : List Nat) (u v w : Nat) : Prop :=
  And (1 <= r.gainUpper)
    (And ((2 : Rat)^(robinRatLogScale r.gainUpper) <= r.gainUpper)
    (And (1 <= r.heightMantissa)
    (And (((u * wilsonBox tail (fun x => x.1^(x.2 + 2) - 1) : Nat) : Rat) <=
      r.gainUpper * ((v * wilsonBox tail (fun x => x.1 * (x.1^(x.2 + 1) - 1)) : Nat) : Rat))
      ((2 : Rat)^r.heightExponent * r.heightMantissa <=
        ((w * wilsonBox tail Prod.fst : Nat) : Rat)))))

instance (r : RobinFiniteRow) (tail : List Nat) (u v w : Nat) :
    Decidable (RobinReducedProductChecksW r tail u v w) :=
  inferInstanceAs (Decidable (And _ (And _ (And _ (And _ _)))))

theorem RobinReducedProductChecksW.toChecks {r : RobinFiniteRow} {tail : List Nat} {u v w : Nat}
    (h : RobinReducedProductChecksW r tail u v w) : RobinReducedProductChecks r tail u v w := by
  unfold RobinReducedProductChecksW at h
  unfold RobinReducedProductChecks
  simpa only [wilsonBox_eq] using h

theorem productChecks_of_fastW {K G c : Nat} {tail : List Nat} {r : RobinFiniteRow}
    {bs : List RobinPrimeProductBlock}
    (hG : G = K.factorial)
    (hChecks : ∀ b, b ∈ bs → FastBlockChecks K G b)
    (hCuts : r.cuts = c :: tail)
    (hCover : RobinPrimeBlocksCover 70850 (c + 1) bs)
    (h : RobinReducedProductChecksW r tail
      ((robinFiniteRow35Blocks.map RobinPrimeProductBlock.numerator).prod *
          (bs.map RobinPrimeProductBlock.numerator).prod)
      ((robinFiniteRow35Blocks.map RobinPrimeProductBlock.denominator).prod *
          (bs.map RobinPrimeProductBlock.denominator).prod)
      ((robinFiniteRow35Blocks.map RobinPrimeProductBlock.baseProduct).prod *
          (bs.map RobinPrimeProductBlock.baseProduct).prod)) :
    RobinFiniteProductChecks r :=
  productChecks_of_fast hG hChecks hCuts hCover h.toChecks

end RobinFinite
