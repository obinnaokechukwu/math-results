module

public import ActualReplyCutChargeAdapter
public import TrailingOriginalMeasuredVisitAttachment

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource

/-- The actual overlap adapter keeps the same physical chronology. -/
theorem trailing_original_measured_reply_cuts_adapter_eq
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (T K : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (observed : runTrailingToReply M source coins T K start = some (finish, rows)) :
    TwoTapes.LowerOverlap.toReplyCuts (trailingOriginalMeasuredVisits M source coins T K observed) =
      trailingOriginalObservedReplyCuts M source coins T K observed :=
  rfl

/-- Apply the original once-only overlap injection to the actual
pre-move scans of this same completed bounded original run. The bound
is over its real measured rows and all original sibling slots. -/
theorem trailing_original_observed_overlap_paid_once
    {p b H : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (T K leaf base : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (observed : runTrailingToReply M source coins T K start = some (finish, rows))
    (branch : 2 ≤ b) (positive : 0 < leaf) (covered : base + b ^ H * leaf ≤ T) :
    let measured := trailingOriginalMeasuredVisits M source coins T K observed
    totalOverlap (TwoTapes.LowerOverlap.actualResourceOverlap measured b H leaf base) ≤
      p * rows.length := by
  intro measured
  exact TwoTapes.LowerOverlap.actual_overlap_discharge_for_reply_core measured b H leaf base
    branch positive covered

end TwoTapes.TrailingInput
