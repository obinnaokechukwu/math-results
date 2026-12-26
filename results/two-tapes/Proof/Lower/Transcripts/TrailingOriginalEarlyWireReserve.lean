module

public import TrailingOriginalLateUniformAdviceReserve

@[expose] public section

namespace TwoTapes.TrailingInput

/-- One same public horizon threshold already reserves the early
leaf's κ fixed-width count words. This uses the original late reserve
at one row and D=0 only as an arithmetic inequality, not as a late run. -/
theorem trailing_original_early_uniform_leaf_wire_reserve
    (p κ c den S leafExp : Nat)
    (large : originalLateAdviceThreshold p κ c den ≤ S)
    (leafExponent : S / 2 ≤ leafExp) :
    (κ * (S + 2)) * den ≤ 2 ^ leafExp := by
  have paid := trailing_original_late_nonpatch_uniform_reserve p κ c den S 0 leafExp 1
    (by decide) (Nat.zero_le _) large leafExponent
  have raw : κ * (S + 2) ≤ originalLateNonpatchAdviceBudget p κ c S 0 1 := by
    unfold originalLateNonpatchAdviceBudget
    have addFields := Nat.mul_le_mul_left (κ * (S + 2)) (by decide : 1 ≤ 2 + (0 + 1) * 1)
    rw [Nat.mul_one] at addFields
    exact Nat.le_trans addFields (Nat.le_add_left _ _)
  calc
    _ = den * (κ * (S + 2)) := Nat.mul_comm _ _
    _ ≤ (4 * den) * originalLateNonpatchAdviceBudget p κ c S 0 1 :=
      Nat.mul_le_mul (by omega) raw
    _ ≤ _ := by simpa only [Nat.one_mul] using paid

/-- The original early description has exactly one mode bit and
κ proposed bits at each of the m/64 selected stages. -/
theorem trailing_original_early_description_fits_same_budget
    (p κ β m radius : Nat) (positive : 0 < m) (within : m ≤ radius) :
    κ * (m / 64) + 1 ≤ (4 * p * β + κ + 4) * radius := by
  have length : m / 64 ≤ radius := Nat.le_trans (Nat.div_le_self _ _) within
  have minOne : 1 ≤ radius := Nat.le_trans positive within
  calc
    _ ≤ κ * radius + radius := Nat.add_le_add (Nat.mul_le_mul_left _ length) minOne
    _ = (κ + 1) * radius := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end TwoTapes.TrailingInput
