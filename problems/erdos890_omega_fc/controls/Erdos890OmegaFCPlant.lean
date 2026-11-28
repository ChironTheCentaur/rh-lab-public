import Erdos890OmegaFC
/-! PLANTED CONTROL: lines 7 and 11 must fail to compile; the rest (the true restatement) must pass. -/
open Filter Real
open scoped ArithmeticFunction.omega

theorem plant1 :
    limsup (fun n ↦ (ω n : EReal) * (log (log n) / log n)) atTop = 2 := Erdos890OmegaFC.erdos_890.variants.omega_limsup

-- liminf in place of limsup (the true liminf is 0: ω(p) = 1 at primes)
theorem plant2 :
    liminf (fun n ↦ (ω n : EReal) * (log (log n) / log n)) atTop = 1 := Erdos890OmegaFC.erdos_890.variants.omega_limsup

theorem true_restated :
    limsup (fun n ↦ (ω n : EReal) * (log (log n) / log n)) atTop = 1 :=
  Erdos890OmegaFC.erdos_890.variants.omega_limsup
