module

public import TrailingOriginalStandardFairGenericSerialWork
public import TrailingOriginalOrdinaryStandardFairWorkExpectation

@[expose] public section

namespace TwoTapes.TrailingInput

open scoped ENNReal
open MeasureTheory FairPrefixMasks FairRationalCut TwoTapes.StagedDecoder

/-- Actual broader trailing serial work is measurable on the genuine
standard bit stream, including streams never completing the target. -/
theorem original_trailing_extended_serial_work_measurable
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut offset : Nat) (s : TrailingState p Q Sym Cmd) :
    Measurable (originalTrailingExtendedSerialWork M source cut offset s) := by
  classical
  let D := originalTrailingExtendedSerialWork M source cut offset s
  let P := pureSerialTimeoutEvent M source cut offset s
  let mask (k : Nat) := tabulatePrefix (offset+k)
    (serialTimeoutFlag M source cut offset s k)
  let A : Nat → Set (Nat → Bool) := fun k => originalOrdinaryMaskSet (mask k)
  let f : Nat → (Nat → Bool) → ℝ≥0∞ := fun k =>
    (A k).indicator (fun _ => ((k+1 : Nat) : ℝ≥0∞))
  have eqP (k : Nat) (x : Nat → Bool) : x ∈ A k ↔ P k x := by
    change maskEventPred (mask k) x ↔ P k x
    rw [show P k = maskEventPred (mask k) from
      pureSerialTimeoutEvent_mask M source cut offset s k (offset+k) (Nat.le_refl _)]
  have measurableA (k : Nat) : MeasurableSet (A k) := by
    have G : MeasurableSet[MeasurableSpace.generateFrom originalOrdinaryMaskFamily] (A k) :=
      MeasurableSpace.measurableSet_generateFrom (show
        A k ∈ originalOrdinaryMaskFamily from ⟨⟨offset+k,mask k⟩,rfl⟩)
    exact Eq.mpr (congrArg (fun space : MeasurableSpace (Nat → Bool) => MeasurableSet[space] (A k))
      original_ordinary_product_sigma_generated_by_masks) G
  have each (k : Nat) : Measurable (f k) :=
    measurable_const.indicator (measurableA k)
  have hit_eq (k : Nat) (x : Nat → Bool) (hit : x ∈ A k) :
      f k x = ((k+1 : Nat) : ℝ≥0∞) := Set.indicator_of_mem hit _
  have nohit_eq (k : Nat) (x : Nat → Bool) (hit : x ∉ A k) :
      f k x = 0 := Set.indicator_of_notMem hit _
  have sharp : D = fun x => ⨆ k, f k x := by
    funext x
    apply le_antisymm
    · by_cases done : ∃ j, runTrailingSerialToReply M source x cut j offset s ≠ none
      · have hD : D x = (Nat.find done : ℝ≥0∞) := by
          unfold D originalTrailingExtendedSerialWork
          rw [dite_eq_left done]
        rw [hD]
        cases index : Nat.find done with
        | zero =>
            rw [Nat.cast_zero]
            exact bot_le
        | succ k =>
            have before : (k : ℝ≥0∞) < D x := by
              rw [hD, index]
              exact Nat.cast_lt.mpr (Nat.lt_succ_self k)
            have hit : x ∈ A k := (eqP k x).2
              ((original_trailing_extended_serial_timeout_iff M source cut offset s k x).mpr before)
            calc
              ((k+1 : Nat) : ℝ≥0∞) = f k x := (hit_eq k x hit).symm
              _ ≤ _ := _root_.le_iSup (fun j => f j x) k
      · have hD : D x = ⊤ := by
          unfold D originalTrailingExtendedSerialWork
          rw [dite_eq_right done]
        rw [hD]
        calc
          ⊤ = (⨆ k : Nat, (k : ℝ≥0∞)) := ENNReal.iSup_natCast.symm
          _ ≤ _ := _root_.iSup_le fun k => by
            have hit : x ∈ A k := (eqP k x).2
              ((original_trailing_extended_serial_timeout_iff M source cut offset s k x).mpr
                (by
                  change (k : ℝ≥0∞) < D x
                  rw [hD]
                  exact ENNReal.natCast_lt_top k))
            calc
              (k : ℝ≥0∞) ≤ ((k+1 : Nat) : ℝ≥0∞) := Nat.cast_le.mpr (Nat.le_succ k)
              _ = f k x := (hit_eq k x hit).symm
              _ ≤ _ := _root_.le_iSup (fun j => f j x) k
    · refine _root_.iSup_le fun k => ?_
      by_cases hit : x ∈ A k
      · rw [hit_eq k x hit]
        have before := (original_trailing_extended_serial_timeout_iff
          M source cut offset s k x).mp ((eqP k x).1 hit)
        unfold D originalTrailingExtendedSerialWork at before ⊢
        by_cases done : ∃ j, runTrailingSerialToReply M source x cut j offset s ≠ none
        · rw [dite_eq_left done] at before ⊢
          exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp before))
        · rw [dite_eq_right done]
          exact le_top
      · rw [nohit_eq k x hit]
        exact bot_le
  change Measurable D
  rw [sharp]
  exact Measurable.iSup each

end TwoTapes.TrailingInput
