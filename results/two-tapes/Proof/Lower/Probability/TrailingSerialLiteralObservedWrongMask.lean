module

public import FairPrefixMaskTabulate
public import FairPrefixObservedWrongOrder
public import TrailingSerialLiteralAbsoluteReplyWindow

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- All literal prefixes of depth `K`, classified by the actual selected
whole reply at cut `d+1`. Silence never sets the mark. -/
def trailingSerialLiteralObservedWrongMask
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (d K : Nat) (start : TrailingState p Q Sym Cmd) (wrong : Reply → Bool) :
    FairPrefixMasks.Mask K :=
  FairPrefixMasks.tabulatePrefix K (fun stream =>
    FairPrefixMasks.observedWrong wrong
      (trailingSerialLiteralAbsoluteReplyAtCap M source stream d K start))

theorem trailing_serial_literal_observed_wrong_mask_eval
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (d K : Nat) (start : TrailingState p Q Sym Cmd) (wrong : Reply → Bool)
    (stream : Nat → Bool) :
    FairPrefixMasks.eval (trailingSerialLiteralObservedWrongMask M source d K start wrong)
        stream 0 =
      FairPrefixMasks.observedWrong wrong
        (trailingSerialLiteralAbsoluteReplyAtCap M source stream d K start) := by
  unfold trailingSerialLiteralObservedWrongMask
  apply FairPrefixMasks.eval_tabulatePrefix_of_locality
  intro a b same
  exact congrArg (FairPrefixMasks.observedWrong wrong)
    (trailing_serial_literal_absolute_reply_prefix M source a b d K start same)

/-- Exact normalized finite counting comparison, expressed by cross
multiplication. The marks are constructed, not supplied. -/
theorem trailing_serial_literal_observed_wrong_mask_count_cross_le
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (d K L : Nat) (start : TrailingState p Q Sym Cmd) (wrong : Reply → Bool)
    (hKL : K ≤ L) :
    FairPrefixMasks.count (trailingSerialLiteralObservedWrongMask M source d K start wrong) *
        2 ^ L ≤
      FairPrefixMasks.count (trailingSerialLiteralObservedWrongMask M source d L start wrong) *
        2 ^ K := by
  exact FairPrefixMasks.count_cross_le_of_observedWrong wrong
    (fun stream => trailingSerialLiteralAbsoluteReplyAtCap M source stream d K start)
    (fun stream => trailingSerialLiteralAbsoluteReplyAtCap M source stream d L start)
    (trailingSerialLiteralObservedWrongMask M source d K start wrong)
    (trailingSerialLiteralObservedWrongMask M source d L start wrong)
    (trailing_serial_literal_observed_wrong_mask_eval M source d K start wrong)
    (trailing_serial_literal_observed_wrong_mask_eval M source d L start wrong)
    (fun stream _ seen => trailing_serial_literal_absolute_reply_window
      M source stream stream d K L start hKL (fun _ _ => rfl) seen)

end TwoTapes.TrailingInput
