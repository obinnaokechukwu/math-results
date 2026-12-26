module

public import Init

@[expose] public section

/-! Exact cross-multiplied fast-child finite uniform probability term. -/

namespace TwoTapes.FixedGridRareArithmetic

def branching (p D : Nat) : Nat := D ^ (2 * p + 4)
def labelRadius (p D : Nat) : Nat := D ^ (2 * p + 3)
def fixedGridConstant (p C : Nat) : Nat := 5 ^ p * C ^ (p + 1)

theorem label_radius_is_branching_div (p D : Nat) (hD : 0 < D) :
    branching p D / D = labelRadius p D := by
  unfold branching labelRadius
  rw [show 2 * p + 4 = (2 * p + 3) + 1 by omega, Nat.pow_succ, Nat.mul_div_cancel _ hD]

private theorem rare_power_balance (p D : Nat) :
    branching p D ^ p * D ^ (p + 1) * D ^ 2 = labelRadius p D ^ (p + 1) := by
  have hSucc : 2 * p + 4 = (2 * p + 3) + 1 := by omega
  have hExp : (2 * p + 4) * p + (p + 1) + 2 = (2 * p + 3) * (p + 1) := by
    rw [hSucc, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  unfold branching labelRadius
  calc
    _ = D ^ ((2 * p + 4) * p + (p + 1) + 2) := by
      rw [← Nat.pow_mul D (2 * p + 4) p,
        ← Nat.pow_add D ((2 * p + 4) * p) (p + 1),
        ← Nat.pow_add D ((2 * p + 4) * p + (p + 1)) 2]
    _ = D ^ ((2 * p + 3) * (p + 1)) := by rw [hExp]
    _ = _ := Nat.pow_mul D (2 * p + 3) (p + 1)

/-- The literal paper count divided by the uniform label-space count
is bounded by a constant times D^-2, expressed exactly in Nat. -/
theorem fixed_grid_ratio_cross_mul (p D C : Nat) (hD : 0 < D) :
    ((2 * branching p D + 3) ^ p * (C * D) ^ (p + 1)) * D ^ 2 ≤
      fixedGridConstant p C * labelRadius p D ^ (p + 1) := by
  let b := branching p D
  have hb : 1 ≤ b := Nat.one_le_pow (2 * p + 4) D hD
  have hFactor : 2 * b + 3 ≤ 5 * b := by omega
  have hPower := Nat.pow_le_pow_left hFactor p
  change (2 * b + 3) ^ p * (C * D) ^ (p + 1) * D ^ 2 ≤ _
  calc
    _ ≤ (5 * b) ^ p * (C * D) ^ (p + 1) * D ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hPower)
    _ = fixedGridConstant p C * (b ^ p * D ^ (p + 1) * D ^ 2) := by
      rw [Nat.mul_pow, Nat.mul_pow]
      unfold fixedGridConstant
      ac_rfl
    _ = _ := by rw [rare_power_balance p D]

/-- Exact arbitrary rational threshold with no conditioning on successful
labels. All counts refer to the full uniform label space, not a conditional
distribution after the resource test. -/
theorem fixed_grid_uniform_rational_threshold (p D C count num den : Nat) (hD : 0 < D)
    (hCount : count ≤ (2 * branching p D + 3) ^ p * (C * D) ^ (p + 1))
    (hThreshold : den * fixedGridConstant p C ≤ num * D ^ 2) :
    den * count ≤ num * labelRadius p D ^ (p + 1) := by
  have hCross : count * D ^ 2 ≤ fixedGridConstant p C * labelRadius p D ^ (p + 1) :=
    Nat.le_trans (Nat.mul_le_mul_right _ hCount) (fixed_grid_ratio_cross_mul p D C hD)
  have hMul : (den * count) * D ^ 2 ≤ (num * labelRadius p D ^ (p + 1)) * D ^ 2 := calc
    (den * count) * D ^ 2 = den * (count * D ^ 2) := by ac_rfl
    _ ≤ den * (fixedGridConstant p C * labelRadius p D ^ (p + 1)) := Nat.mul_le_mul_left den hCross
    _ = (den * fixedGridConstant p C) * labelRadius p D ^ (p + 1) := by ac_rfl
    _ ≤ (num * D ^ 2) * labelRadius p D ^ (p + 1) := Nat.mul_le_mul_right _ hThreshold
    _ = (num * labelRadius p D ^ (p + 1)) * D ^ 2 := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hMul (Nat.pow_pos hD)

/-- Explicit finite cutoff for any positive rational threshold. It
proves smallness of this label term only, not the separate exceptional
data probability eta or the complete lower bound. -/
theorem fixed_grid_uniform_eventually_small (p D C count num den : Nat)
    (hD : 0 < D) (hNum : 0 < num)
    (hCount : count ≤ (2 * branching p D + 3) ^ p * (C * D) ^ (p + 1))
    (hCutoff : den * fixedGridConstant p C ≤ D) :
    den * count ≤ num * labelRadius p D ^ (p + 1) := by
  have hDD : D ≤ D ^ 2 := by
    rw [Nat.pow_two]
    have hOne : 1 ≤ D := hD
    simpa using Nat.mul_le_mul_right D hOne
  have hNumD : D ^ 2 ≤ num * D ^ 2 := by
    have hOne : 1 ≤ num := hNum
    simpa using Nat.mul_le_mul_right (D ^ 2) hOne
  exact fixed_grid_uniform_rational_threshold p D C count num den hD hCount
    (Nat.le_trans hCutoff (Nat.le_trans hDD hNumD))

end TwoTapes.FixedGridRareArithmetic
