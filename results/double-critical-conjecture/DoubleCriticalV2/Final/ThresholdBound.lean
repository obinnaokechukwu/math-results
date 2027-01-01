module

public import DoubleCritical.Basic
import Mathlib.Tactic.NormNum

@[expose] public section
namespace DoubleCriticalV2

theorem direct_kStar_lt_two_pow_254 : DoubleCritical.kStar < 2 ^ 254 := by
  change 10 * 2 ^ 100 * 3 ^ 95 + 1 < (2 : ℕ) ^ 254
  norm_num

end DoubleCriticalV2
