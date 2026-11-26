import LeanClassics.RobinSF7Small
import LeanClassics.RobinSF7Fin
import LeanClassics.RobinSevenFreeTheta

/-!
# Robin's inequality for every 7-free `n > 5040`, from `ThetaDusart` alone (rung S3 + final assembly)

* **`smallRange7`**: `SmallRange7` holds (no hypothesis). Three ranges: `5041 ≤ n ≤ 5759` (`RobinFinite`),
  `5760 ≤ n ≤ 10000` (`RobinSF7Fin`, kernel chunks), and `10000 < n`, `log n < 663` (`RobinSF7Small`, the
  colossally-abundant Lagrangian bound with 59 kernel-checked segments).
* **`robinIneq_of_sevenFree`**: `ThetaDusart 3.7 e^{16.12}` ⇒ Robin for every 7-free `n > 5040`.
* **`robinIneq_of_sevenFree3`**: the same from `ThetaDusart 3 2000`.
-/

open Real LeanClassics.Robin LeanClassics.RobinSevenFree

namespace LeanClassics.RobinSevenFreeTheta

/-- **Rung S3**: Robin for every 7-free `n > 5040` with `log n < 663`. -/
theorem smallRange7 : SmallRange7 := by
  intro n h7 hn h663
  rcases le_or_gt n 5759 with h | h
  · exact RobinFinite.robinIneq_of_le_5759 hn h
  rcases le_or_gt n 10000 with h' | h'
  · exact RobinSF7CA.robinIneq_5760_10000 (by omega) h'
  · exact RobinSF7CA.robinIneq_of_ca_range h7 h' h663

/-- **Robin's inequality for every 7-free `n > 5040`**, from `|θ(x) − x| ≤ 3.7 x/log² x` for `x ≥ e^{16.12}`. -/
theorem robinIneq_of_sevenFree (hθ : MertensThirdTheta.ThetaDusart (37 / 10) (exp (1612 / 100))) :
    ∀ n : ℕ, SevenFree n → 5040 < n → RobinIneq n :=
  robinIneq_of_sevenFree_of_theta hθ smallRange7

/-- The same from `ThetaDusart 3 2000` (Dusart's theorem form). -/
theorem robinIneq_of_sevenFree3 (hθ : MertensThirdTheta.ThetaDusart 3 2000) :
    ∀ n : ℕ, SevenFree n → 5040 < n → RobinIneq n :=
  robinIneq_of_sevenFree_of_theta3 hθ smallRange7

end LeanClassics.RobinSevenFreeTheta
