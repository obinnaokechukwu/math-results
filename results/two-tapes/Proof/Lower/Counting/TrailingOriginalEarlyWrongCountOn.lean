module

public import AdaptiveInitFiniteOutcomeListLaw
public import TrailingOriginalEarlyWrongMaskWordCensus

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.AdaptiveCube

/-- The already exact original-word census, expressed with the manuscript's
original count API. No fact about a probability measure is used. -/
theorem trailing_original_early_wrong_mask_countOn
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (d K : Nat) (start : TrailingState p Q Sym Cmd) (truth : Reply) :
    FairPrefixMasks.count (trailingOriginalEarlyWrongMask M source d K start truth) =
      countOn (fun w => originalEarlyWrongBit d truth
        (runTrailingSerialToReply M source (readAt w) (d+1) K 0 start)) (words K) := by
  exact trailing_original_early_wrong_mask_word_census M source d K start truth

/-- Distinct literal serial depths with the same original early probe,
source, and prescribed tuple. Both counts are the actual original countOn. -/
theorem trailing_original_early_wrong_countOn_cross_le
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (d K L : Nat) (start : TrailingState p Q Sym Cmd) (truth : Reply) (hKL : K ≤ L) :
    countOn (fun w => originalEarlyWrongBit d truth
        (runTrailingSerialToReply M source (readAt w) (d+1) K 0 start)) (words K) * 2 ^ L ≤
      countOn (fun w => originalEarlyWrongBit d truth
        (runTrailingSerialToReply M source (readAt w) (d+1) L 0 start)) (words L) * 2 ^ K := by
  rw [← trailing_original_early_wrong_mask_countOn M source d K start truth,
    ← trailing_original_early_wrong_mask_countOn M source d L start truth]
  exact trailing_original_early_wrong_mask_count_cross_le M source d K L start truth hKL

end TwoTapes.TrailingInput
