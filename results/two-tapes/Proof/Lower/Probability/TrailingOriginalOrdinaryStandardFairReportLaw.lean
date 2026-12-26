module

public import TrailingOriginalOrdinaryStandardFairMeasure
public import TrailingOriginalOrdinaryFairCapMasks
public import FairRationalCutIncreasingMeasure
public import FairRationalCutMaskMeasurable
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section

/-! The literal whole ordinary pre-report probability in the genuine
standard fair law and in the verified original pure rational cuts. -/

namespace TwoTapes.TrailingInput

open scoped ENNReal
open MeasureTheory TwoTapes.StagedDecoder FairPrefixMasks FairRationalCut

/-- A real lower cut retains all negative tests, including at zero
mass. For nonnegative tests use the genuine extended nonnegative value. -/
def originalOrdinaryStandardLower (mass : ℝ≥0∞) (q : Rat) : Prop :=
  q < 0 ∨ originalOrdinaryFairRationalValue q < mass

private theorem original_ordinary_lower_ofRat_iff (a : Rat) (ha : 0 ≤ a) (q : Rat) :
    (ofRat a ha).lower q ↔ originalOrdinaryStandardLower (originalOrdinaryFairRationalValue a) q := by
  change q < a ↔ q < 0 ∨ originalOrdinaryFairRationalValue q < originalOrdinaryFairRationalValue a
  by_cases neg : q < 0
  · exact ⟨fun _ => Or.inl neg, fun _ => lt_of_lt_of_le neg ha⟩
  · have qNonneg : 0 ≤ (q : ℝ) := Rat.cast_nonneg.mpr (le_of_not_gt neg)
    have realOrder : originalOrdinaryFairRationalValue q < originalOrdinaryFairRationalValue a ↔
        q < a := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg qNonneg).trans Rat.cast_lt
    exact ⟨fun before => Or.inr (realOrder.mpr before),
      fun hit => hit.elim (fun h => False.elim (neg h)) realOrder.mp⟩

private theorem original_ordinary_strict_iSup_iff (a : ℝ≥0∞) (f : Nat → ℝ≥0∞) :
    a < (⨆ i, f i) ↔ ∃ i, a < f i := by
  constructor
  · intro below
    by_contra denied
    have bound : ∀ i, f i ≤ a :=
      fun i => le_of_not_gt (fun hi => denied ⟨i,hi⟩)
    exact (not_lt_of_ge (_root_.iSup_le bound)) below
  · rintro ⟨i,hi⟩
    exact lt_of_lt_of_le hi (_root_.le_iSup f i)

/-- A literal finite event has the same lower rational tests on
both the actual standard measure and the checked pure prefix law. -/
theorem original_ordinary_standard_mask_lower_iff {n : Nat} (m : Mask n) (q : Rat) :
    (rationalMaskOuterCost (maskEventPred m)).lower q ↔
      originalOrdinaryStandardLower (originalOrdinaryStandardFair (originalOrdinaryMaskSet m)) q := by
  rw [rationalMaskOuterCost_mask, original_ordinary_standard_fair_mask]
  exact original_ordinary_lower_ofRat_iff (ratWeight m) (ratWeight_nonnegative m) q

/-- The two continuity-from-below theorems apply to precisely the
same sequence of finite original cap events. -/
theorem original_ordinary_standard_increasing_masks_lower_iff
    (P : Nat → (Nat → Bool) → Prop) (monotone : PredIncreasing P)
    (represented : ∀ i, ∃ n, ∃ mask : Mask n, ∀ x, maskEventPred mask x ↔ P i x)
    (q : Rat) :
    (rationalMaskOuterCost (fun x => ∃ i, P i x)).lower q ↔
      originalOrdinaryStandardLower (originalOrdinaryStandardFair {x | ∃ i, P i x}) q := by
  let S : Nat → Set (Nat → Bool) := fun i => {x | P i x}
  have each (i : Nat) : PurePrefixMeasurable (P i) ∧
      ((rationalMaskOuterCost (P i)).lower q ↔
        originalOrdinaryStandardLower (originalOrdinaryStandardFair (S i)) q) := by
    obtain ⟨n,m,eq⟩ := represented i
    have event : P i = maskEventPred m := funext fun x => propext (eq x).symm
    have setEq : S i = originalOrdinaryMaskSet m := by
      change {x | P i x} = {x | maskEventPred m x}
      rw [event]
    constructor
    · rw [event]
      exact purePrefixMeasurable_mask m
    · rw [event,setEq]
      exact original_ordinary_standard_mask_lower_iff m q
  have monotoneSet : Monotone S := fun i j ij x hx => monotone i j ij x hx
  have union : {x | ∃ i, P i x} = ⋃ i, S i := by
    ext x
    change (∃ i, P i x) ↔ x ∈ (⋃ i, S i)
    have hx : x ∈ (⋃ i, S i) ↔ ∃ i, x ∈ S i := Set.mem_iUnion
    change x ∈ (⋃ i, S i) ↔ ∃ i, P i x at hx
    exact hx.symm
  have massEq : originalOrdinaryStandardFair {x | ∃ i, P i x} =
      ⨆ i, originalOrdinaryStandardFair (S i) := by
    rw [union, monotoneSet.measure_iUnion]
  rw [purePrefixFair_increasing_union P (fun i => (each i).1) monotone, massEq]
  change (q < 0 ∨ ∃ i, (rationalMaskOuterCost (P i)).lower q) ↔
    (q < 0 ∨ originalOrdinaryFairRationalValue q < ⨆ i, originalOrdinaryStandardFair (S i))
  rw [original_ordinary_strict_iSup_iff]
  constructor
  · rintro (neg | ⟨i,hit⟩)
    · exact Or.inl neg
    · exact ((each i).2.mp hit).elim Or.inl (fun h => Or.inr ⟨i,h⟩)
  · rintro (neg | ⟨i,hit⟩)
    · exact Or.inl neg
    · exact Or.inr ⟨i,(each i).2.mpr (Or.inr hit)⟩

/-- Actual whole designated report success for an arbitrary fixed
ordinary word, with the original blank/clock and no per-step error
independence assumption. -/
theorem original_ordinary_standard_pre_report_lower_iff
    {p arity : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ) (virtualBlank : Γ)
    (actions : CommandSchedule (OriginalPaperParallelAction arity Γ))
    (initial : ReplayState p Q Sym) (r : Nat) (q : Rat) :
    (rationalMaskOuterCost (fun x => ∃ L,
      OriginalPaperOrdinaryPreReportEvent M virtualBlank actions initial r L x)).lower q ↔
    originalOrdinaryStandardLower
      (originalOrdinaryStandardFair {x | ∃ L,
        OriginalPaperOrdinaryPreReportEvent M virtualBlank actions initial r L x}) q := by
  refine original_ordinary_standard_increasing_masks_lower_iff
    (fun L x => OriginalPaperOrdinaryPreReportEvent M virtualBlank actions initial r L x)
    (fun i j ij x => original_ordinary_pre_report_cap_mono M virtualBlank actions initial r i j ij x)
    (fun i => ⟨i, original_ordinary_pre_report_cap_mask M virtualBlank actions initial r i⟩) q

end TwoTapes.TrailingInput
