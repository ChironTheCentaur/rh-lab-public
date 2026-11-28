import RobinFinite.Fast
import RobinFinite.BigG
import WashingtonYang.Finite.OddRow

/-!
# First-layer prime products for W3 rows

A row with first cut `c` takes its first-layer products over the primes `≤ c` from a prefix of
Robin1984's 105 trial-division blocks (`robinFiniteRow35Blocks`, covering `[0, 70850)`), then
row-specific patch blocks up to `c + 1`: Robin1984-style trial-division blocks
(`RobinPrimeProductBlockChecks`) and robin_finite's gcd-with-`1008!` blocks (`FastBlockChecks`).
The higher layers are computed by robin_finite's `wilsonBox`.
-/

namespace WashingtonYang.Finite

open Robin1984 RobinFinite

theorem productChecks_of_patches {c : Nat} {tail : List Nat} {r : RobinFiniteRow} {i : Nat}
    {ts fs : List RobinPrimeProductBlock}
    (hCuts : r.cuts = c :: tail)
    (hts : ∀ b ∈ ts, RobinPrimeProductBlockChecks b)
    (hfs : ∀ b ∈ fs, FastBlockChecks bigK bigG b)
    (hCover : RobinPrimeBlocksCover 0 (c + 1) (robinFiniteRow35Blocks.take i ++ ts ++ fs))
    (h : RobinReducedProductChecksW r tail
      ((robinFiniteRow35Blocks.take i ++ ts ++ fs).map RobinPrimeProductBlock.numerator).prod
      ((robinFiniteRow35Blocks.take i ++ ts ++ fs).map RobinPrimeProductBlock.denominator).prod
      ((robinFiniteRow35Blocks.take i ++ ts ++ fs).map RobinPrimeProductBlock.baseProduct).prod) :
    RobinFiniteProductChecks r := by
  have hv : ∀ b ∈ robinFiniteRow35Blocks.take i ++ ts ++ fs,
      robinPrimeBlockProduct b.start b.count (fun p => p ^ 2 - 1) = b.numerator ∧
      robinPrimeBlockProduct b.start b.count (fun p => p * (p - 1)) = b.denominator ∧
      robinPrimeBlockProduct b.start b.count (fun p => p) = b.baseProduct := by
    intro b hb
    simp only [List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · have hc := robinFiniteRow35Blocks_checks b (List.mem_of_mem_take hb)
      exact ⟨hc.numerator_eq, hc.denominator_eq, hc.baseProduct_eq⟩
    · have hc := hts b hb
      exact ⟨hc.numerator_eq, hc.denominator_eq, hc.baseProduct_eq⟩
    · exact (hfs b hb).values bigG_eq
  exact RobinFiniteProductChecks.of_first_layer_products hCuts
    (hCover.prime_prefix _ _ (fun b hb => (hv b hb).1))
    (hCover.prime_prefix _ _ (fun b hb => (hv b hb).2.1))
    (hCover.prime_prefix _ _ (fun b hb => (hv b hb).2.2)) h.toChecks

end WashingtonYang.Finite
