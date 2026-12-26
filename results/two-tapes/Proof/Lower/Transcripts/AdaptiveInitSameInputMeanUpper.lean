module

public import AdaptiveInitActualCostWrongProjection

@[expose] public section

namespace TwoTapes.TrailingInput
open TwoTapes.AdaptiveCube

/-- The bound is for one fixed input and its literal serial capped cost.
It transfers to the same fixed input in the canonical ambient rectangle. -/
theorem trailing_same_input_capped_mean_upper_to_table
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : TwoTapes.StagedDecoder.CommandSchedule Cmd)
    (T K mean : Nat) (s : TrailingState p Q Sym Cmd) (reset : s.work.header.nextCoin = 0)
    (serialUpper : scoreTotal (fun w => originalOutcomeCost K
      (runTrailingSerialToReply M source (readAt w) T K 0 s)) (words K) ≤ mean * 2^K) :
    scoreTotal (fun w => originalOutcomeCost K
      (runTrailingToReply M source (fun i j => readAt w (j*T+i)) T K s))
        (words (T*K)) ≤ mean * 2^(T*K) := by
  have law := trailing_actual_finite_capped_cost_sum M source T K s reset
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide) : 0 < 2^K)
  rw [← law]
  calc
    _ ≤ (mean * 2^K) * 2^(T*K) := Nat.mul_le_mul_right _ serialUpper
    _ = _ := by ac_rfl

/-- Canonical timeout budget from the exact row charge: not wrongness, and not
discarded from the denominator. This is the list-facing twin of the already
checked indexEventCount debit; it only exists for the intervening list law. -/
theorem finite_same_input_timeout_budget
    {W : Type} {p : Nat} {Q Cmd Sym Reply : Type}
    (eval : W → AttemptOutcome p Q Cmd Sym Reply) (ws : List W)
    (K mean factor mass : Nat) (positive : 0 < K) (chooseK : factor * mean ≤ K)
    (sameInputUpper : scoreTotal (fun w => originalOutcomeCost K (eval w)) ws ≤ mean * mass) :
    factor * countOn (fun w => originalOutcomeTimeout (eval w)) ws ≤ mass := by
  have charged := original_timeout_count_paid_by_cost eval ws K
  apply Nat.le_of_mul_le_mul_left _ positive
  calc
    _ = factor * (K * countOn (fun w => originalOutcomeTimeout (eval w)) ws) := by ac_rfl
    _ ≤ factor * scoreTotal (fun w => originalOutcomeCost K (eval w)) ws :=
      Nat.mul_le_mul_left _ charged
    _ ≤ factor * (mean * mass) := Nat.mul_le_mul_left _ sameInputUpper
    _ = (factor * mean) * mass := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ chooseK

end TwoTapes.TrailingInput
