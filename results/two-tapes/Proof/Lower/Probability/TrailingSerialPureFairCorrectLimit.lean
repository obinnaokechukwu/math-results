module

public import FairRationalCutMaskMeasurable
public import FairRationalCutIncreasingMeasure
public import TrailingSerialOperationalUniformCap

@[expose] public section

namespace TwoTapes.TrailingInput
open FairPrefixMasks FairRationalCut TwoTapes.StagedDecoder

/-- The original designated whole reply; an absent reply is not success. -/
def pureSerialObservedCorrectEvent {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (t : SerialCorrectTest p Q Cmd Sym Reply)
    (K : Nat) : CutStream → Prop :=
  fun x => trailingSerialLiteralAbsoluteReplyAtCap M t.source x t.ordinal K t.start = some t.truth

theorem pureSerialObservedCorrectEvent_mask {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (t : SerialCorrectTest p Q Cmd Sym Reply)
    (K : Nat) : pureSerialObservedCorrectEvent M t K = maskEventPred (serialCorrectMask M t K) := by
  funext x
  exact propext (serialCorrectMask_eval M t K x).symm

theorem pureSerialObservedCorrectEvent_increasing {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (t : SerialCorrectTest p Q Cmd Sym Reply) :
    PredIncreasing (pureSerialObservedCorrectEvent M t) := by
  intro K L h x hit
  exact trailing_serial_literal_absolute_reply_window M t.source x x t.ordinal K L t.start
    h (fun _ _ => rfl) hit

/-- Continuity for observing the actual correct whole reply, not the
complement of the wrong event. -/
theorem pureSerialCorrect_limit {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (t : SerialCorrectTest p Q Cmd Sym Reply) :
    rationalMaskOuterCost (fun x => ∃ K, pureSerialObservedCorrectEvent M t K x) =
      iSup (fun K => ratMaskWeightCut (serialCorrectMask M t K)) := by
  let E := pureSerialObservedCorrectEvent M t
  have measurable (K : Nat) : PurePrefixMeasurable (E K) := by
    change PurePrefixMeasurable (pureSerialObservedCorrectEvent M t K)
    rw [pureSerialObservedCorrectEvent_mask]
    exact purePrefixMeasurable_mask _
  have mass (K : Nat) : rationalMaskOuterCost (E K) = ratMaskWeightCut (serialCorrectMask M t K) := by
    change rationalMaskOuterCost (pureSerialObservedCorrectEvent M t K) = _
    rw [pureSerialObservedCorrectEvent_mask, rationalMaskOuterCost_mask]
  exact (purePrefixFair_increasing_union E measurable
    (pureSerialObservedCorrectEvent_increasing M t)).trans (congrArg iSup (funext mass))

/-- Every strict nonnegative rational threshold in the limiting correct
event is already attained in one actual finite-cap correct mask. -/
theorem pureSerialCorrect_finite_cap {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (t : SerialCorrectTest p Q Cmd Sym Reply)
    (q : Rat) (nonnegative : 0 ≤ q)
    (hit : (rationalMaskOuterCost (fun x => ∃ K, pureSerialObservedCorrectEvent M t K x)).lower q) :
    ∃ K, q < ratWeight (serialCorrectMask M t K) := by
  rw [pureSerialCorrect_limit] at hit
  change q < 0 ∨ ∃ K, (ratMaskWeightCut (serialCorrectMask M t K)).lower q at hit
  rcases hit with neg | ⟨K, good⟩
  · exact False.elim ((Rat.not_lt.mpr nonnegative) neg)
  · exact ⟨K, good⟩

end TwoTapes.TrailingInput
