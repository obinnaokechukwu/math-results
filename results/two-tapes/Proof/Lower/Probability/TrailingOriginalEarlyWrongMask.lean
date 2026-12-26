module

public import TrailingOriginalEarlyWrongBitCore
public import TrailingSerialLiteralObservedWrongMask

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- Classify the actual emitted whole reply against the prescribed tuple. -/
noncomputable def trailingWholeReplyDisagrees {Reply : Type} (truth answer : Reply) : Bool := by
  classical
  exact decide (answer ≠ truth)

/-- Exact old Boolean detector, not a redefinition: a miss is false and an
actual selected answer is wrong exactly when that whole tuple is unequal. -/
theorem original_early_wrong_bit_eq_observed_wrong
    {p : Nat} {Q Cmd Sym Reply : Type}
    (d : Nat) (truth : Reply) (o : AttemptOutcome p Q Cmd Sym Reply) :
    originalEarlyWrongBit d truth o =
      FairPrefixMasks.observedWrong (trailingWholeReplyDisagrees truth)
        (o.bind (fun result => trailingAbsoluteReplyAt result.2 d)) := by
  classical
  unfold originalEarlyWrongBit
  generalize o.bind (fun result => trailingAbsoluteReplyAt result.2 d) = picked
  cases picked with
  | none => simp [FairPrefixMasks.observedWrong]
  | some selected =>
      change decide (∃ answer, some selected = some answer ∧ answer ≠ truth) =
        decide (selected ≠ truth)
      apply decide_eq_decide.mpr
      constructor
      · intro given
        obtain ⟨answer, same, distinct⟩ := given
        have sameReply : selected = answer := Option.some.inj same
        exact fun equal => distinct (sameReply.symm.trans equal)
      · intro distinct
        exact ⟨selected, rfl, distinct⟩

/-- Literal finite mask for the authenticated original early-reply detector. -/
noncomputable def trailingOriginalEarlyWrongMask
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (d K : Nat) (start : TrailingState p Q Sym Cmd) (truth : Reply) :
    FairPrefixMasks.Mask K :=
  trailingSerialLiteralObservedWrongMask M source d K start (trailingWholeReplyDisagrees truth)

theorem trailing_original_early_wrong_mask_eval
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (d K : Nat) (start : TrailingState p Q Sym Cmd) (truth : Reply) (stream : Nat → Bool) :
    FairPrefixMasks.eval (trailingOriginalEarlyWrongMask M source d K start truth) stream 0 =
      originalEarlyWrongBit d truth
        (runTrailingSerialToReply M source stream (d+1) K 0 start) := by
  calc
    _ = FairPrefixMasks.observedWrong (trailingWholeReplyDisagrees truth)
          (trailingSerialLiteralAbsoluteReplyAtCap M source stream d K start) :=
      trailing_serial_literal_observed_wrong_mask_eval
        M source d K start (trailingWholeReplyDisagrees truth) stream
    _ = originalEarlyWrongBit d truth
          (runTrailingSerialToReply M source stream (d+1) K 0 start) :=
      (original_early_wrong_bit_eq_observed_wrong d truth
        (runTrailingSerialToReply M source stream (d+1) K 0 start)).symm

/-- Original fixed-source, fixed-ordinal finite counts with their true
different chronological depths. This is not a probabilistic bound. -/
theorem trailing_original_early_wrong_mask_count_cross_le
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (d K L : Nat) (start : TrailingState p Q Sym Cmd) (truth : Reply) (hKL : K ≤ L) :
    FairPrefixMasks.count (trailingOriginalEarlyWrongMask M source d K start truth) * 2 ^ L ≤
      FairPrefixMasks.count (trailingOriginalEarlyWrongMask M source d L start truth) * 2 ^ K := by
  exact trailing_serial_literal_observed_wrong_mask_count_cross_le
    M source d K L start (trailingWholeReplyDisagrees truth) hKL

end TwoTapes.TrailingInput
