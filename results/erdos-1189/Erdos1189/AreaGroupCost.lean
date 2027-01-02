module
public import Erdos1189.PackedModuliCount
public import Erdos1189.TwoSurvivors
import Mathlib.Tactic.NormNum

@[expose] public section
open scoped BigOperators
namespace Erdos1189

/-- On actual digits of primes at least five, the real packing mass is
exactly the natural number of recorded rows. -/
theorem areaGroupCost_eq (N : ℕ) (V : Finset (Digit N))
    (hV : ∀ i∈V,5≤digitAlphabet N i) :
    packWeight (areaDigitWeight N) V = (twoDigitCost (digitAlphabet N) V:ℝ) := by
  unfold packWeight twoDigitCost
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [areaDigitWeight,ite_eq_left (hV i hi),Nat.cast_sub (show 2≤digitAlphabet N i from (by decide : 2≤5).trans (hV i hi))]
  norm_num

end Erdos1189
