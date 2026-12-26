module

public import ExactLowerHorizonEnd
public import ReciprocalSourceScaleSet
public import AlphaAdviceBudget

@[expose] public section

/-! One explicit horizon cutoff supplies every required dyadic large-scale inequality. -/

namespace TwoTapes.WindowList

open TwoTapes.FixedGridRareArithmetic
open TwoTapes.AlphaAdviceBudget

def explicitReciprocalHorizonSCutoff (p β c g : Nat) : Nat :=
  let den := 512 * (2 ^ g) ^ 2
  let rare := actualReciprocalRareDenominator g
  let listWidth := actualReciprocalListCoefficient p β g
  let budget := 4 + (7 + 2 * g) + 3 * den + 12 * den * metadataCoefficient p (p + 1) c + 6 * (2 * rare) * (p + 1)
  12 + 2 * budget + (2 * rare) * fixedGridConstant p listWidth + 2 ^ (4 * ((2 * p + 4) + 1)) + 1

def explicitReciprocalHorizonTCutoff (p β c g : Nat) : Nat := 2 ^ (explicitReciprocalHorizonSCutoff p β c g + 1)

theorem reciprocal_horizon_size_from_T_cutoff (p β c g T : Nat)
    (hT : explicitReciprocalHorizonTCutoff p β c g ≤ T) :
    explicitReciprocalHorizonSCutoff p β c g ≤ horizonS T := by
  let S₀ := explicitReciprocalHorizonSCutoff p β c g
  have hPow : (2 : Nat) ^ S₀ * 2 ≤ T := by
    change (2 : Nat) ^ (S₀ + 1) ≤ T at hT
    simpa only [Nat.pow_succ] using hT
  have hHalf : (2 : Nat) ^ S₀ ≤ T / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < (2 : Nat))).mpr hPow
  have hNonzero : T / 2 ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < (2 : Nat))) hHalf)
  exact (Nat.le_log2 hNonzero).mpr hHalf

/-- The numerical hypotheses in the actual reciprocal rarity theorem
co-occur for every S above this one fixed bound. The sizes do not depend
on the input, coin table, cutoff K, or which parent/child is selected. -/
theorem reciprocal_source_horizon_thresholds_all_hold (p β c g S : Nat)
    (h : explicitReciprocalHorizonSCutoff p β c g ≤ S) :
    let D := 2 ^ ceilBinaryLog S
    let den := 512 * (2 ^ g) ^ 2
    let rare := actualReciprocalRareDenominator g
    let C := actualReciprocalListCoefficient p β g
    12 ≤ S ∧ 2 * lowerBranchLog S p + 4 ≤ S ∧
    4 ≤ S / 2 ∧ 7 + 2 * g ≤ lowerLeafExponent S p ∧ S / 2 ≤ lowerLeafExponent S p ∧
    3 * den ≤ S / 2 ∧ 12 * den * metadataCoefficient p (p + 1) c ≤ S / 2 ∧
    6 * (2 * rare) * (p + 1) ≤ S / 2 ∧ (2 * rare) * fixedGridConstant p C ≤ D ^ 2 := by
  intro D den rare C
  let budget := 4 + (7 + 2 * g) + 3 * den + 12 * den * metadataCoefficient p (p + 1) c +
    6 * (2 * rare) * (p + 1)
  let term := (2 * rare) * fixedGridConstant p C
  let e := 4 * ((2 * p + 4) + 1)
  change 12 + 2 * budget + term + 2 ^ e + 1 ≤ S at h
  have hStem : 12 + 2 * budget + term ≤ S := by
    exact Nat.le_trans (Nat.le_add_right _ (2 ^ e)) (Nat.le_trans (Nat.le_add_right _ 1) h)
  have hBase : 12 + 2 * budget ≤ S := Nat.le_trans (Nat.le_add_right _ term) hStem
  have hS : 12 ≤ S := Nat.le_trans (Nat.le_add_right 12 _) hBase
  have hTerm : term ≤ S := Nat.le_trans (Nat.le_add_left _ _) hStem
  have hDouble : 2 * budget ≤ S := Nat.le_trans (Nat.le_add_left _ _) hBase
  have hBudget : budget ≤ S / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < (2 : Nat))).mpr
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm budget 2)) hDouble)
  have hPow : 2 ^ e ≤ S - 1 := by omega
  have hNZ : S - 1 ≠ 0 := by omega
  have hExp : e ≤ (S - 1).log2 := (Nat.le_log2 hNZ).mpr hPow
  have hReserve := lower_branch_reserve_eventually S p (by omega) hExp
  have hRoot := lower_exact_tree_scale S p (by omega)
  have hLeaf : S / 2 ≤ lowerLeafExponent S p := by
    have hBounds : (2 : Nat) ^ (S / 2) ≤ 2 ^ lowerLeafExponent S p := hRoot.2.2.1
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : Nat))).mp hBounds
  have hSmallD : term ≤ D ^ 2 := by
    have hDS : S ≤ D := (lower_dyadic_d_rounding S (by omega)).2.1
    have hDp : 0 < D := Nat.pow_pos (by decide : 0 < (2 : Nat))
    have hDD : D ≤ D ^ 2 := by
      rw [Nat.pow_two]
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left D hDp
    exact Nat.le_trans hTerm (Nat.le_trans hDS hDD)
  dsimp only [budget] at hBudget
  exact ⟨hS, hReserve, by omega, by omega, hLeaf, by omega, by omega, by omega, hSmallD⟩

/-- The actual dyadic arity is divisible by four, with genuine half and
quarter widths for conditioning and the exact middle-child count. -/
theorem lower_exact_arity_halves_and_quarters (p S : Nat) (hS : 2 ≤ S) :
    let b := branching p (2 ^ ceilBinaryLog S)
    2 ≤ b ∧ 0 < b / 2 ∧ b = 2 * (b / 2) ∧ b = 4 * (b / 4) := by
  let e := ceilBinaryLog S
  let b := branching p (2 ^ e)
  have he : 0 < e := (lower_dyadic_d_rounding S hS).1
  have hPow : b = 2 ^ (e * (2 * p + 4)) := by
    change (2 ^ e) ^ (2 * p + 4) = _
    exact (Nat.pow_mul 2 e (2 * p + 4)).symm
  have hE : 2 ≤ e * (2 * p + 4) := by
    calc
      _ ≤ 2 * e := by omega
      _ ≤ (2 * p + 4) * e := Nat.mul_le_mul_right _ (by omega)
      _ = _ := Nat.mul_comm _ _
  have hTwo : 2 ∣ b := by
    rw [hPow, show (2 : Nat) = 2 ^ 1 from rfl]
    exact Nat.pow_dvd_pow 2 (Nat.le_trans (by decide : 1 ≤ 2) hE)
  have hFour : 4 ∣ b := by
    rw [hPow, show (4 : Nat) = 2 ^ 2 from rfl]
    exact Nat.pow_dvd_pow 2 hE
  have hb : 2 ≤ b := by
    rw [hPow]
    have hh := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hE
    exact Nat.le_trans (by decide : 2 ≤ (2 : Nat) ^ 2) hh
  have ht : b = 2 * (b / 2) := (Nat.div_mul_cancel hTwo).symm.trans (Nat.mul_comm _ _)
  have hf : b = 4 * (b / 4) := (Nat.div_mul_cancel hFour).symm.trans (Nat.mul_comm _ _)
  change 2 ≤ b ∧ 0 < b / 2 ∧ b = 2 * (b / 2) ∧ b = 4 * (b / 4)
  exact ⟨hb, Nat.div_pos hb (by decide : 0 < (2 : Nat)), ht, hf⟩

/-- Translate the verified natural-valued capped mean ledger coefficient
to the stated asymptotic scale. The packet size factor is kept explicit. -/
theorem reciprocal_ledger_mean_to_log_scale (T p factor mean : Nat) (hS : 2 ≤ horizonS T)
    (hLarge : 2 * lowerBranchLog (horizonS T) p ≤ horizonS T)
    (hMean : lowerDepth (horizonS T) p * (2 ^ horizonS T / 2) ≤ factor * mean) :
    T * T.log2 ≤ ((128 * (2 * p + 4)) * (T.log2).log2) * (factor * mean) := by
  let S := horizonS T
  let N := 2 ^ S
  let H := lowerDepth S p
  let C := ((64 * (2 * p + 4)) * (T.log2).log2)
  have hEven : 2 ∣ N := by
    change 2 ^ 1 ∣ (2 : Nat) ^ S
    exact Nat.pow_dvd_pow 2 (by omega)
  have hTwice : N * H = 2 * (H * (N / 2)) := by
    calc
      _ = ((N / 2) * 2) * H := by rw [Nat.div_mul_cancel hEven]
      _ = _ := by ac_rfl
  calc
    _ ≤ C * (N * H) := lower_horizon_log_conversion T p hS hLarge
    _ = (2 * C) * (H * (N / 2)) := by rw [hTwice]; ac_rfl
    _ ≤ (2 * C) * (factor * mean) := Nat.mul_le_mul_left _ hMean
    _ = _ := by
      unfold C
      rw [show (128 : Nat) = 2 * 64 from rfl]
      ac_rfl

end TwoTapes.WindowList
