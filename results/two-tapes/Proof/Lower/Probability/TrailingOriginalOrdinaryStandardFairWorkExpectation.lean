module

public import TrailingOriginalOrdinaryStandardFairFiniteTail
public import TrailingOriginalOrdinaryFairCapMasks
public import Mathlib.Data.Nat.Find

@[expose] public section

/-! Extended actual ordinary work charge: the least accepted integer
work cap on this exact trace, and infinity if the report doesn’t complete.
Finite timeout masks give a conventional measurable charge and its
one-sided standard expected-time lower bound on the same fixed word. -/

namespace TwoTapes.TrailingInput

open scoped ENNReal
open MeasureTheory TwoTapes.StagedDecoder FairPrefixMasks FairRationalCut Set

noncomputable def originalOrdinaryExtendedActionWork
    {p arity : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ)
    (actions : CommandSchedule (OriginalPaperParallelAction arity Γ))
    (initial : ReplayState p Q Sym) (reports offset : Nat) (x : Nat → Bool) : ℝ≥0∞ := by
  classical
  exact if done : ∃ k, OriginalPaperOrdinaryActionWorkSuccess M actions x initial reports offset k
    then (Nat.find done : ℝ≥0∞) else ⊤

/-- The extended charge agrees with the actual success event at
every integer budget, not merely with one truncation. -/
theorem original_ordinary_extended_action_work_at_most
    {p arity : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ)
    (actions : CommandSchedule (OriginalPaperParallelAction arity Γ))
    (initial : ReplayState p Q Sym) (reports offset k : Nat) (x : Nat → Bool) :
    originalOrdinaryExtendedActionWork M actions initial reports offset x ≤ (k : ℝ≥0∞) ↔
      OriginalPaperOrdinaryActionWorkSuccess M actions x initial reports offset k := by
  classical
  unfold originalOrdinaryExtendedActionWork
  by_cases done : ∃ j, OriginalPaperOrdinaryActionWorkSuccess M actions x initial reports offset j
  · rw [dite_eq_left done]
    exact ⟨fun h => original_ordinary_action_work_success_mono M actions x initial reports
      offset (Nat.find done) k (Nat.cast_le.mp h) (Nat.find_spec done),
      fun h => Nat.cast_le.mpr (Nat.find_min' done h)⟩
  · rw [dite_eq_right done]
    exact ⟨fun h => False.elim ((not_le_of_gt (ENNReal.natCast_lt_top k)) h),
      fun h => False.elim (done ⟨k,h⟩)⟩

/-- Noncompletion is not treated as cost zero or as an ordinary
finite row: it has exactly the standard extended charge infinity. -/
theorem original_ordinary_extended_action_work_eq_top_iff
    {p arity : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ)
    (actions : CommandSchedule (OriginalPaperParallelAction arity Γ))
    (initial : ReplayState p Q Sym) (reports offset : Nat) (x : Nat → Bool) :
    originalOrdinaryExtendedActionWork M actions initial reports offset x = ⊤ ↔
      ¬ ∃ k, OriginalPaperOrdinaryActionWorkSuccess M actions x initial reports offset k := by
  classical
  unfold originalOrdinaryExtendedActionWork
  by_cases done : ∃ j, OriginalPaperOrdinaryActionWorkSuccess M actions x initial reports offset j
  · rw [dite_eq_left done]
    exact ⟨fun h => False.elim (ENNReal.natCast_ne_top _ h), fun absent => False.elim (absent done)⟩
  · rw [dite_eq_right done]
    exact ⟨fun _ => done, fun _ => rfl⟩

private theorem original_ordinary_extended_failure_charge
    {p arity : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ)
    (actions : CommandSchedule (OriginalPaperParallelAction arity Γ))
    (initial : ReplayState p Q Sym) (reports offset k : Nat) (x : Nat → Bool)
    (failure : ¬ OriginalPaperOrdinaryActionWorkSuccess M actions x initial reports offset k) :
    ((k+1 : Nat) : ℝ≥0∞) ≤ originalOrdinaryExtendedActionWork M actions initial reports offset x := by
  classical
  unfold originalOrdinaryExtendedActionWork
  by_cases done : ∃ j, OriginalPaperOrdinaryActionWorkSuccess M actions x initial reports offset j
  · rw [dite_eq_left done]
    have before : k < Nat.find done := by
      apply Nat.lt_of_not_ge
      intro after
      exact failure (original_ordinary_action_work_success_mono M actions x initial reports offset
        (Nat.find done) k after (Nat.find_spec done))
    exact Nat.cast_le.mpr (Nat.succ_le_of_lt before)
  · rw [dite_eq_right done]
    exact le_top

private theorem original_ordinary_extended_work_measurable_of_actual_masks
    {p arity : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ)
    (actions : CommandSchedule (OriginalPaperParallelAction arity Γ))
    (initial : ReplayState p Q Sym) (reports offset : Nat)
    (depth : Nat → Nat) (mask : (k : Nat) → Mask (depth k))
    (maskEq : ∀ k x, maskEventPred (mask k) x ↔
      ¬ OriginalPaperOrdinaryActionWorkSuccess M actions x initial reports offset k) :
    Measurable (originalOrdinaryExtendedActionWork M actions initial reports offset) := by
  classical
  let A : Nat → Set (Nat → Bool) := fun k => originalOrdinaryMaskSet (mask k)
  let f : Nat → (Nat → Bool) → ℝ≥0∞ := fun k =>
    (A k).indicator (fun _ => ((k+1 : Nat) : ℝ≥0∞))
  have hit_eq (k : Nat) (x : Nat → Bool) (hit : x ∈ A k) :
      f k x = ((k+1 : Nat) : ℝ≥0∞) :=
    Set.indicator_of_mem hit _
  have nohit_eq (k : Nat) (x : Nat → Bool) (notHit : x ∉ A k) : f k x = 0 :=
    Set.indicator_of_notMem notHit _
  have measurableA (k : Nat) : MeasurableSet (A k) := by
    have G : MeasurableSet[MeasurableSpace.generateFrom originalOrdinaryMaskFamily] (A k) :=
      MeasurableSpace.measurableSet_generateFrom (show
        A k ∈ originalOrdinaryMaskFamily from ⟨⟨depth k,mask k⟩,rfl⟩)
    exact Eq.mpr (congrArg (fun space : MeasurableSpace (Nat → Bool) => MeasurableSet[space] (A k))
      original_ordinary_product_sigma_generated_by_masks) G
  have each (k : Nat) : Measurable (f k) :=
    measurable_const.indicator (measurableA k)
  have sharp :
      originalOrdinaryExtendedActionWork M actions initial reports offset = fun x => ⨆ k, f k x := by
    funext x
    apply le_antisymm
    · by_cases done : ∃ j, OriginalPaperOrdinaryActionWorkSuccess M actions x initial reports offset j
      · unfold originalOrdinaryExtendedActionWork
        rw [dite_eq_left done]
        cases index : Nat.find done with
        | zero =>
            rw [Nat.cast_zero]
            exact bot_le
        | succ k =>
            have short : k < Nat.find done := by
              rw [index]
              exact Nat.lt_succ_self k
            have failure := Nat.find_min done short
            have hit : x ∈ A k := (maskEq k x).2 failure
            change ((k+1 : Nat) : ℝ≥0∞) ≤ ⨆ j, f j x
            calc
              ((k+1 : Nat) : ℝ≥0∞) = f k x := (hit_eq k x hit).symm
              _ ≤ _ := _root_.le_iSup (fun j => f j x) k
      · rw [(original_ordinary_extended_action_work_eq_top_iff M actions initial reports offset x).mpr done]
        calc
          ⊤ = (⨆ k : Nat, (k : ℝ≥0∞)) := ENNReal.iSup_natCast.symm
          _ ≤ _ := _root_.iSup_le fun k => by
            have fail : ¬ OriginalPaperOrdinaryActionWorkSuccess M actions x initial reports offset k :=
              fun h => done ⟨k,h⟩
            have hit : x ∈ A k := (maskEq k x).2 fail
            calc
              (k : ℝ≥0∞) ≤ ((k+1 : Nat) : ℝ≥0∞) := Nat.cast_le.mpr (Nat.le_succ k)
              _ = f k x := (hit_eq k x hit).symm
              _ ≤ _ := _root_.le_iSup (fun j => f j x) k
    · refine _root_.iSup_le fun k => ?_
      by_cases hit : x ∈ A k
      · rw [hit_eq k x hit]
        exact original_ordinary_extended_failure_charge M actions initial reports offset k x
          ((maskEq k x).1 hit)
      · rw [nohit_eq k x hit]
        exact bot_le
  rw [sharp]
  exact Measurable.iSup each

/-- A supplied genuine compiled T-prefix whose original physical
rational work cut is paid gives one and the same ordinary fixed word.
Its last pre-report uses the original stationary dummy, its true
extended work is measurable, and the standard integral pays every
nonnegative rational test below the same threshold. -/
theorem original_ordinary_standard_work_of_supplied_prefix
    {p arity : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ) (encode : Bool → Γ)
    (virtualBlank : Γ) (initial : ReplayState p Q Sym)
    (zero : initial.header.ordinal = 0) (T : Nat) (positive : 0 < T)
    (source : CommandSchedule (StoreTuple arity))
    (supplied : ∀ i, i < T → (source i).isSome = true)
    (threshold : Rat)
    (paid : ∀ q : Rat, q < threshold →
      (cutSeries (fun k => rationalMaskOuterCost (fun x =>
        ¬ OriginalPaperOrdinaryPhysicalWorkSuccess M encode virtualBlank source x initial T 0 k))).lower q) :
    ∃ word : Fin (T+1) → OriginalPaperParallelAction arity Γ,
      (word ⟨T,Nat.lt_succ_self T⟩ = fun _ => (virtualBlank,.stay)) ∧
      let D := originalOrdinaryExtendedActionWork M
        (originalPaperScheduleOfFiniteActionWord word) initial (T+1) 0
      Measurable D ∧
      ∀ q : Rat, 0 ≤ q → q < threshold →
        originalOrdinaryFairRationalValue q <
          MeasureTheory.lintegral originalOrdinaryStandardFair D := by
  classical
  obtain ⟨word,dummy,prefixEq,masks⟩ := original_ordinary_fixed_word_timeout_masks
    M encode virtualBlank source initial zero T positive supplied
  let acts := originalPaperScheduleOfFiniteActionWord word
  let P (k : Nat) (x : Nat → Bool) :=
    ¬ OriginalPaperOrdinaryActionWorkSuccess M acts x initial (T+1) 0 k
  let mask (k : Nat) : Mask (T+k) := Classical.choose (masks k)
  have maskEq (k : Nat) (x : Nat → Bool) : maskEventPred (mask k) x ↔ P k x :=
    Classical.choose_spec (masks k) x
  let D := originalOrdinaryExtendedActionWork M acts initial (T+1) 0
  have measurable : Measurable D :=
    original_ordinary_extended_work_measurable_of_actual_masks M acts initial (T+1) 0
      (fun k => T+k) mask maskEq
  refine ⟨word,dummy,measurable,?_⟩
  intro q nonneg below
  have same (k : Nat) (x : Nat → Bool) :
      P k x ↔ ¬ OriginalPaperOrdinaryPhysicalWorkSuccess M encode virtualBlank source x initial T 0 k :=
    not_congr ((original_paper_ordinary_action_work_iff_compiled_prefix
      M encode virtualBlank source acts initial zero T 0 k positive x prefixEq).symm)
  have eq : (fun k => rationalMaskOuterCost (P k)) =
      fun k => rationalMaskOuterCost (fun x =>
        ¬ OriginalPaperOrdinaryPhysicalWorkSuccess M encode virtualBlank source x initial T 0 k) :=
    funext fun k => congrArg rationalMaskOuterCost (funext fun x => propext (same k x))
  have cut : (cutSeries (fun k => rationalMaskOuterCost (P k))).lower q := by
    rw [eq]
    exact paid q below
  exact original_ordinary_standard_finite_mask_tail_lower (fun k => T+k) mask P maskEq D
    (original_ordinary_extended_failure_charge M acts initial (T+1) 0) q nonneg cut

end TwoTapes.TrailingInput
