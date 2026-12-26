module

public import FairPrefixMaskOriginalWordCensus
public import TrailingOriginalEarlyWrongMask

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.AdaptiveCube

/-- The actual original early wrong mask counts precisely the original
`K`-word list with the unchanged early-reply detector at cutoff `d+1`. -/
theorem trailing_original_early_wrong_mask_word_census
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (d K : Nat) (start : TrailingState p Q Sym Cmd) (truth : Reply) :
    FairPrefixMasks.count (trailingOriginalEarlyWrongMask M source d K start truth) =
      ((words K).filter (fun w => originalEarlyWrongBit d truth
        (runTrailingSerialToReply M source (readAt w) (d+1) K 0 start))).length := by
  rw [FairPrefixMasks.count_eq_original_word_filter]
  have same : (fun w : List Bool => FairPrefixMasks.eval
      (trailingOriginalEarlyWrongMask M source d K start truth) (readAt w) 0) =
        (fun w => originalEarlyWrongBit d truth
          (runTrailingSerialToReply M source (readAt w) (d+1) K 0 start)) := by
    funext w
    exact trailing_original_early_wrong_mask_eval M source d K start truth (readAt w)
  rw [same]

end TwoTapes.TrailingInput
