import LeanClassics.RobinCheck
-- Run: lake env lean controls/RobinChunkPlant.lean ; it MUST fail with exactly four errors, one per
-- plant below (plant_chunk_exception, plant_abundancy_tight, plant_sigma_value, plant_sqrt_bound).
open LeanClassics.RobinCheck

-- 1. chunk 2310..2519 of RobinFiniteB extended by one number to 2520, an exception: the kernel must
--    evaluate chunkOK to false
theorem plant_chunk_exception : chunkOK 3570908045100 1000000000000 2310 50 211 = true := by
  decide +kernel

-- 2. the abundancy bound with 19344 in place of 19345: equality at m = 5040, so it must fail
theorem plant_abundancy_tight : chunkOK 19344 5040 2521 70 2520 = true := by
  decide +kernel

-- 3. a wrong value of sigma(5040) = 19344
theorem plant_sigma_value : sumPairs 5040 70 = 19345 := by
  decide +kernel

-- 4. the square-root side condition of robinIneq_of_chunk with r too small (chunk 2521..3150, r = 10)
theorem plant_sqrt_bound : 2521 + 630 ≤ (10 + 1) * (10 + 1) := by
  norm_num
