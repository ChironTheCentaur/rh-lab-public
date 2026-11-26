import LeanClassics.RobinSF7CATab

/-!
# 7-free Robin, rung S3: the colossally-abundant range `log 10000 ≤ log n ≤ 663`

Kernel checks of the generated table and segments (`RobinSF7CATab`), and `robinIneq_of_ca_range`.
-/

open Real LeanClassics.Robin LeanClassics.RobinPrimorialUncond LeanClassics.RobinSevenFree

namespace LeanClassics.RobinSF7CA

theorem tab_ok : tab.all entryOK = true := by decide +kernel

theorem cover_ok : coverOK tab 800 = true := by decide +kernel

theorem segs_ok : segs.all (segOK tab 800) = true := by decide +kernel

theorem covers_ok : covers segs a0 663 = true := by decide +kernel

theorem a0_ok : a0 ≤ (lg 10000).lo := by decide +kernel

/-- **The colossally-abundant range**: Robin for every 7-free `n > 10000` with `log n < 663`. -/
theorem robinIneq_of_ca_range {n : ℕ} (h7 : SevenFree n) (hn : 10000 < n) (h663 : log (n : ℝ) < 663) :
    RobinIneq n := by
  have hn0 : n ≠ 0 := by omega
  have ha : (a0 : ℝ) ≤ log n := by
    have h1 : (a0 : ℝ) ≤ (lg 10000).lo := by exact_mod_cast a0_ok
    have h2 := lg_lo (q := 10000) (by norm_num)
    have h3 : log (10000 : ℝ) ≤ log n := log_le_log (by norm_num) (by exact_mod_cast hn.le)
    push_cast at h2
    linarith
  obtain ⟨s, hs, h1, h2⟩ := covers_sound segs a0 663 covers_ok (log n) ha (by exact_mod_cast h663)
  exact robinIneq_of_seg hn0 h7 (by norm_num) tab_ok cover_ok (List.all_eq_true.mp segs_ok s hs) h1 h2

end LeanClassics.RobinSF7CA
