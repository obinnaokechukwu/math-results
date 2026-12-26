module

public import TrailingOriginalOrdinaryStandardFairReportLaw
public import TrailingSerialPureFairCorrectLimit
public import TrailingSerialPureFairTailExpectation

@[expose] public section

namespace TwoTapes.TrailingInput

open scoped ENNReal
open MeasureTheory FairPrefixMasks FairRationalCut TwoTapes.StagedDecoder

/-- The broader trailing-input model's actual designated reply event
uses the same standard fair measure on the original bit stream.
No finite-state eager-input simulation or hypothetical rarity premise. -/
theorem original_trailing_standard_correct_lower_iff
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply)
    (t : SerialCorrectTest p Q Cmd Sym Reply) (q : Rat) :
    (rationalMaskOuterCost (fun x => ∃ K,
      pureSerialObservedCorrectEvent M t K x)).lower q ↔
      originalOrdinaryStandardLower
        (originalOrdinaryStandardFair
          {x | ∃ K, pureSerialObservedCorrectEvent M t K x}) q := by
  refine original_ordinary_standard_increasing_masks_lower_iff
    (pureSerialObservedCorrectEvent M t)
    (pureSerialObservedCorrectEvent_increasing M t) ?_ q
  intro K
  refine ⟨K, serialCorrectMask M t K, ?_⟩
  intro x
  rw [pureSerialObservedCorrectEvent_mask]

/-- Exact standard-measure lower cut for one actual generic timeout,
including noncompletion, with the unchanged absolute coin offset. -/
theorem original_trailing_standard_timeout_lower_iff
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply)
    (source : CommandSchedule Cmd) (cut offset j : Nat)
    (s : TrailingState p Q Sym Cmd) (q : Rat) :
    (rationalMaskOuterCost (pureSerialTimeoutEvent M source cut offset s j)).lower q ↔
      originalOrdinaryStandardLower (originalOrdinaryStandardFair
        {x | pureSerialTimeoutEvent M source cut offset s j x}) q := by
  rw [pureSerialTimeoutEvent_mask M source cut offset s j (offset+j) (Nat.le_refl _)]
  exact original_ordinary_standard_mask_lower_iff _ q

end TwoTapes.TrailingInput
