module

public import BalancedLabelSampleSplit

@[expose] public section

/-! Exact original chronological leading leaf count, without a staged-run proof dependency. -/

namespace TwoTapes.StagedDecoder

open TwoTapes.BalancedRateWindows

def locationLeadingLeaves {half target d : Nat} (loc : FixedRateLocation half target d) : Nat :=
  match loc with
  | .here => 0
  | @FixedRateLocation.child _ _ k slot below =>
    slot.val * (2 * half) ^ k + locationLeadingLeaves below

end TwoTapes.StagedDecoder
