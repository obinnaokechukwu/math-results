module

public import ExactReciprocalHorizonFeasibility
public import TrailingOriginalLateUniformAdviceReserve

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.WindowList TwoTapes.FixedGridRareArithmetic

/-- Retain the historical canonical source/horizon exactly; increase
only the eventual lower cutoff to cover the authentic trailing-mode
metadata and the extra early-mode packet. -/
def originalTrailingTwoModeSCutoff (p β c g : Nat) : Nat :=
  explicitReciprocalHorizonSCutoff p β c g +
    originalLateAdviceThreshold p (p + 1) c (512 * (2 ^ g) ^ 2) +
    (4 * actualReciprocalRareDenominator g) *
      fixedGridConstant p (actualReciprocalListCoefficient p β g)

def originalTrailingTwoModeTCutoff (p β c g : Nat) : Nat :=
  2 ^ (originalTrailingTwoModeSCutoff p β c g + 1)

/-- The new reserves are constants for a fixed machine and confidence.
The historical paper S, ceiling exponent, source depth, and leaf
exponent are not redefined. Every large enough T satisfies both former
and new elementary growth obligations, uniformly in table and child. -/
theorem trailing_original_two_mode_horizon_allowances
    (p β c g T : Nat) (enough : originalTrailingTwoModeTCutoff p β c g ≤ T) :
    let S := horizonS T
    let DE := ceilBinaryLog S
    let H := lowerDepth S p
    let le := lowerLeafExponent S p
    let den := 512 * (2 ^ g) ^ 2
    let rare := actualReciprocalRareDenominator g
    2 ≤ T ∧ 12 ≤ S ∧ 2 * lowerBranchLog S p + 4 ≤ S ∧ H ≤ S ∧
    originalLateAdviceThreshold p (p + 1) c den ≤ S ∧
    7 + 2 * g ≤ le ∧ S / 2 ≤ le ∧ 4 ≤ S / 2 ∧
    3 * den ≤ S / 2 ∧ 6 * (2 * rare) * (p + 1) ≤ S / 2 ∧
    (4 * rare) * fixedGridConstant p (actualReciprocalListCoefficient p β g) ≤ 2 ^ DE := by
  intro S DE H le den rare
  let S0 := originalTrailingTwoModeSCutoff p β c g
  have high : (2 : Nat) ^ S0 * 2 ≤ T := by
    simpa only [originalTrailingTwoModeTCutoff, Nat.pow_succ] using enough
  have rawPositive : 0 < (2 : Nat) ^ S0 := Nat.pow_pos (by decide)
  have Ttwo : 2 ≤ T := by
    calc
      _ = 1 * 2 := rfl
      _ ≤ 2 ^ S0 * 2 := Nat.mul_le_mul_right 2 rawPositive
      _ ≤ _ := high
  have hLowerHalf : (2 : Nat) ^ S0 ≤ T / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr high
  have halfNonzero : T / 2 ≠ 0 :=
    Nat.ne_of_gt (Nat.lt_of_lt_of_le rawPositive hLowerHalf)
  have sourceEnough : S0 ≤ S := (Nat.le_log2 halfNonzero).mpr hLowerHalf
  let old := explicitReciprocalHorizonSCutoff p β c g
  let late := originalLateAdviceThreshold p (p + 1) c den
  let lists := (4 * rare) * fixedGridConstant p (actualReciprocalListCoefficient p β g)
  have sum : old + late + lists ≤ S := sourceEnough
  have oldReserve : old ≤ S := by omega
  have lateReserve : late ≤ S := by omega
  have listReserve : lists ≤ S := by omega
  obtain ⟨Sbig, branch, hHalf, granular, leaf, etaScale, _, etaCut, _⟩ :=
    reciprocal_source_horizon_thresholds_all_hold p β c g S oldReserve
  have left : S ≤ 2 ^ DE := (lower_dyadic_d_rounding S (by omega)).2.1
  exact ⟨Ttwo, Sbig, branch, Nat.div_le_self _ _, lateReserve, granular, leaf, hHalf,
    etaScale, etaCut, Nat.le_trans listReserve left⟩

end TwoTapes.TrailingInput
