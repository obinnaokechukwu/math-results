module

public import TrailingOriginalTwoModeHorizonAllowances
public import TrailingOriginalPaperStrongLogScale

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.WindowList TwoTapes.FixedGridRareArithmetic

/-- The verified current finite ledger coefficient; this is a notation
for the exact original two-mode debit, not a new charge. -/
abbrev originalStoreCappedLedgerCoefficient (p β g : Nat) : Nat :=
  4 * (2 * (2 ^ g - 1)) * (2 + ((4 * (512 * (2 ^ g) ^ 2)) * (p * β + 1)) * p)

/-- The paper's fixed dyadic tree and the checked two-mode arithmetic.
All sizes are chosen from the original horizon, independently of the
input, the coin stream, any correctness test, and the billing cap. -/
theorem trailing_original_paper_log_parameters (p β c g T : Nat)
    (enough : originalTrailingTwoModeTCutoff p β c g ≤ T) (hg : 3 ≤ g) :
    let S := horizonS T
    let DE := ceilBinaryLog S
    let D := 2 ^ DE
    let H := lowerDepth S p
    let le := lowerLeafExponent S p
    let N := 2 ^ S
    let b := branching p D
    let half := b / 2
    let a := b / 4
    let unit := (2 ^ le) / (4 * b)
    let den := 512 * (2 ^ g) ^ 2
    let rare := actualReciprocalRareDenominator g
    let F := (32 * (2 * p + 4)) * (T.log2).log2
    0 < unit ∧ 0 < 2 * half ∧ 2 * half = 4 * a ∧ 2 * half = b ∧
    H * labelRadius p D ≤ 2 * half ∧ originalLateAdviceThreshold p (p + 1) c den ≤ S ∧
    T < 4 * N ∧ D ≤ 2 * S ∧ D ≤ 2 * half ∧ S ≤ D ∧
    4 * ((2 * half) * unit) = 2 ^ le ∧ 64 ∣ 4 * ((2 * half) * unit) ∧
    (2 * half) ^ H * (4 * ((2 * half) * unit)) = N ∧ N + N ≤ T ∧
    H ≤ S ∧ 7 + 2 * g ≤ le ∧ S / 2 ≤ le ∧ 4 ≤ S / 2 ∧ 3 * den ≤ S / 2 ∧
    6 * (2 * rare) * (p + 1) ≤ S / 2 ∧
    (4 * rare) * fixedGridConstant p (actualReciprocalListCoefficient p β g) ≤ D ∧
    0 < F ∧ 0 < originalStoreCappedLedgerCoefficient p β g ∧
    T * (T.log2 + 1) ≤ F * (H * (N / 2)) := by
  intro S DE D H le N b half a unit den rare F
  obtain ⟨hT, hS12, reserve, hH, late, granular, leafHalf, halfEnough,
      etaScale, etaCut, listCut⟩ :=
    trailing_original_two_mode_horizon_allowances p β c g T enough
  have hS : 2 ≤ S := Nat.le_trans (by decide) hS12
  have rounding := lower_horizon_exact_rounding T hT
  have dRounding := lower_dyadic_d_rounding S hS
  have treeScale := lower_exact_tree_scale S p hS
  have leafUnit := lower_leaf_unit_exact S p hS12 reserve
  have arity := lower_exact_arity_halves_and_quarters p S hS
  have twoHalf : 2 * half = b := arity.2.2.1.symm
  have fourQuarter : b = 4 * a := arity.2.2.2
  have hb : 0 < 2 * half := by
    rw [twoHalf]
    exact Nat.lt_of_lt_of_le (by decide : 0 < 2) arity.1
  have group : 2 * half = 4 * a := twoHalf.trans fourQuarter
  have swing : H * labelRadius p D ≤ 2 * half := by
    rw [twoHalf]
    exact treeScale.2.2.2.2
  have dPositive : 0 < D := Nat.pow_pos (by decide)
  have dArity : D ≤ 2 * half := by
    rw [twoHalf]
    change D ≤ D ^ (2 * p + 4)
    calc
      _ = D ^ 1 := (Nat.pow_one D).symm
      _ ≤ _ := Nat.pow_le_pow_right dPositive (by omega)
  have width : 4 * ((2 * half) * unit) = 2 ^ le := calc
    _ = 4 * (b * unit) := congrArg (fun radix : Nat => 4 * (radix * unit)) twoHalf
    _ = (4 * b) * unit := (Nat.mul_assoc 4 b unit).symm
    _ = _ := leafUnit.2.2.2
  have divisor : 64 ∣ 4 * ((2 * half) * unit) := by
    rw [width]
    exact leafUnit.2.1
  have queryWidth : (2 * half) ^ H * (4 * ((2 * half) * unit)) = N := by
    rw [width, twoHalf]
    exact treeScale.1
  have covered : N + N ≤ T := by
    simpa only [Nat.two_mul] using rounding.1
  have Ntwo : 2 ≤ N := calc
    _ = 2 ^ 1 := rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide : 1 ≤ 2) hS)
  have hFour : 4 ≤ T := by omega
  have logTwo : 2 ≤ T.log2 := (Nat.le_log2 (by omega : T ≠ 0)).mpr hFour
  have loglogOne : 1 ≤ (T.log2).log2 :=
    (Nat.le_log2 (by omega : T.log2 ≠ 0)).mpr logTwo
  have Fpos : 0 < F :=
    Nat.mul_pos (Nat.mul_pos (by decide : 0 < 32) (by omega))
      (Nat.lt_of_lt_of_le Nat.zero_lt_one loglogOne)
  have powerTwo : 2 ≤ 2 ^ g := calc
    _ = 2 ^ 1 := rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have factorPos : 0 < 2 * (2 ^ g - 1) :=
    Nat.mul_pos (by decide : 0 < 2) (Nat.sub_pos_of_lt (by omega))
  have Cpos : 0 < originalStoreCappedLedgerCoefficient p β g :=
    Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) factorPos) (by omega)
  have oldSBound : explicitReciprocalHorizonSCutoff p β c g ≤ originalTrailingTwoModeSCutoff p β c g := by
    unfold originalTrailingTwoModeSCutoff
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have oldTBound : explicitReciprocalHorizonTCutoff p β c g ≤ originalTrailingTwoModeTCutoff p β c g :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (Nat.add_le_add_right oldSBound 1)
  have oldEnough : explicitReciprocalHorizonSCutoff p β c g ≤ S :=
    reciprocal_horizon_size_from_T_cutoff p β c g T (Nat.le_trans oldTBound enough)
  have oldPower : 2 ^ (4 * ((2 * p + 4) + 1)) ≤ S - 1 := by
    unfold explicitReciprocalHorizonSCutoff at oldEnough
    dsimp only at oldEnough
    omega
  have surplus : 4 * ((2 * p + 4) + 1) ≤ (S - 1).log2 :=
    (Nat.le_log2 (by omega : S - 1 ≠ 0)).mpr oldPower
  have logLower : T * (T.log2 + 1) ≤ F * (H * (N / 2)) :=
    lower_horizon_log_upper_numerator_bound T p (Nat.le_trans (by decide : 8 ≤ 12) hS12) surplus
  exact ⟨leafUnit.2.2.1, hb, group, twoHalf, swing, late, rounding.2.1,
    Nat.le_of_lt dRounding.2.2, dArity, dRounding.2.1, width, divisor,
    queryWidth, covered, hH, granular, leafHalf, halfEnough, etaScale, etaCut, listCut,
    Fpos, Cpos, logLower⟩

end TwoTapes.TrailingInput
