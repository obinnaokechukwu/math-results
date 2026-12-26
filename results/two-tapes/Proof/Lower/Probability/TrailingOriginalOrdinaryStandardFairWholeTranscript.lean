module

public import TrailingOriginalOrdinaryStandardFairReportLaw
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-! Exact simultaneous whole-report success on the original fixed
ordinary word. One common original fuel cap, not independent reports. -/

namespace TwoTapes.TrailingInput

open scoped ENNReal
open MeasureTheory TwoTapes.StagedDecoder FairPrefixMasks FairRationalCut Set

def originalOrdinaryWholePreReportsAtCap
    {p arity U : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ) (virtualBlank : Γ)
    (word : Fin U → OriginalPaperParallelAction arity Γ)
    (initial : ReplayState p Q Sym) (L : Nat) (x : Nat → Bool) : Prop :=
  ∀ r : Fin U, OriginalPaperOrdinaryPreReportEvent M virtualBlank
    (originalPaperScheduleOfFiniteActionWord word) initial r.val L x

def originalOrdinaryWholePreReports
    {p arity U : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ) (virtualBlank : Γ)
    (word : Fin U → OriginalPaperParallelAction arity Γ)
    (initial : ReplayState p Q Sym) (x : Nat → Bool) : Prop :=
  ∀ r : Fin U, ∃ L, OriginalPaperOrdinaryPreReportEvent M virtualBlank
    (originalPaperScheduleOfFiniteActionWord word) initial r.val L x

/-- The same deterministic chronological ordinary report event is
increasing with its allowed cap. -/
theorem original_ordinary_whole_pre_reports_mono
    {p arity U : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ) (virtualBlank : Γ)
    (word : Fin U → OriginalPaperParallelAction arity Γ)
    (initial : ReplayState p Q Sym) (L K : Nat) (le : L ≤ K) (x : Nat → Bool) :
    originalOrdinaryWholePreReportsAtCap M virtualBlank word initial L x →
      originalOrdinaryWholePreReportsAtCap M virtualBlank word initial K x := by
  intro h r
  exact original_ordinary_pre_report_cap_mono M virtualBlank
    (originalPaperScheduleOfFiniteActionWord word) initial r.val L K le x (h r)

/-- A finite conjunction of eventual actual report successes is
exactly eventual simultaneous success at one common original cap. -/
theorem original_ordinary_whole_pre_reports_common_cap
    {p arity U : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ) (virtualBlank : Γ)
    (word : Fin U → OriginalPaperParallelAction arity Γ)
    (initial : ReplayState p Q Sym) (x : Nat → Bool) :
    originalOrdinaryWholePreReports M virtualBlank word initial x ↔
      ∃ L, originalOrdinaryWholePreReportsAtCap M virtualBlank word initial L x := by
  classical
  constructor
  · intro full
    let caps (r : Fin U) : Nat := Classical.choose (full r)
    let L := Finset.univ.sup caps
    refine ⟨L, fun r => ?_⟩
    have atCap := Classical.choose_spec (full r)
    have below : caps r ≤ L := Finset.le_sup (s := Finset.univ) (f := caps) (Finset.mem_univ r)
    exact original_ordinary_pre_report_cap_mono M virtualBlank
      (originalPaperScheduleOfFiniteActionWord word) initial r.val (caps r) L below x atCap
  · rintro ⟨L,h⟩ r
    exact ⟨L,h r⟩

/-- All original reports of this fixed word at a common cap use
exactly a finite prefix mask at that cap, evaluated on the same bits. -/
theorem original_ordinary_whole_pre_reports_cap_mask
    {p arity U : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ) (virtualBlank : Γ)
    (word : Fin U → OriginalPaperParallelAction arity Γ)
    (initial : ReplayState p Q Sym) (L : Nat) :
    ∃ mask : Mask L, ∀ x, maskEventPred mask x ↔
      originalOrdinaryWholePreReportsAtCap M virtualBlank word initial L x := by
  classical
  let P := originalOrdinaryWholePreReportsAtCap M virtualBlank word initial L
  let testAll : (Nat → Bool) → Bool := fun x => if P x then true else false
  have localEval : ∀ x y, (∀ j, j < L → x j = y j) → testAll x = testAll y := by
    intro x y agree
    have each (r : Fin U) :
        OriginalPaperOrdinaryPreReportEvent M virtualBlank
          (originalPaperScheduleOfFiniteActionWord word) initial r.val L x ↔
        OriginalPaperOrdinaryPreReportEvent M virtualBlank
          (originalPaperScheduleOfFiniteActionWord word) initial r.val L y := by
      obtain ⟨m,h⟩ := original_ordinary_pre_report_cap_mask M virtualBlank
        (originalPaperScheduleOfFiniteActionWord word) initial r.val L
      have same : eval m x 0 = eval m y 0 :=
        eval_congr m x y 0 (fun j hj => by simpa only [Nat.zero_add] using agree j hj)
      have exactMask : maskEventPred m x ↔ maskEventPred m y := by
        change eval m x 0 = true ↔ eval m y 0 = true
        rw [same]
      exact (h x).symm.trans (exactMask.trans (h y))
    have same : P x ↔ P y := ⟨fun px r => (each r).1 (px r),fun py r => (each r).2 (py r)⟩
    by_cases live : P x
    · exact (ite_eq_left live).trans (ite_eq_left (same.mp live)).symm
    · have notY : ¬ P y := fun liveY => live (same.mpr liveY)
      exact (ite_eq_right live).trans (ite_eq_right notY).symm
  refine ⟨tabulatePrefix L testAll, fun x => ?_⟩
  change eval (tabulatePrefix L testAll) x 0 = true ↔ P x
  rw [eval_tabulatePrefix_of_locality L testAll x localEval]
  by_cases live : P x <;> simp [testAll,live]

/-- The original pure rational lower tests of genuine whole
transcript success equal the standard fair ones, not tests of the
individual marginals. -/
theorem original_ordinary_standard_whole_pre_reports_lower_iff
    {p arity U : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ) (virtualBlank : Γ)
    (word : Fin U → OriginalPaperParallelAction arity Γ)
    (initial : ReplayState p Q Sym) (q : Rat) :
    (rationalMaskOuterCost (originalOrdinaryWholePreReports M virtualBlank word initial)).lower q ↔
      originalOrdinaryStandardLower
        (originalOrdinaryStandardFair {x | originalOrdinaryWholePreReports M virtualBlank word initial x}) q := by
  have event : originalOrdinaryWholePreReports M virtualBlank word initial =
      fun x => ∃ L, originalOrdinaryWholePreReportsAtCap M virtualBlank word initial L x :=
    funext fun x => propext (original_ordinary_whole_pre_reports_common_cap M virtualBlank word initial x)
  rw [event]
  exact original_ordinary_standard_increasing_masks_lower_iff
    (originalOrdinaryWholePreReportsAtCap M virtualBlank word initial)
    (fun i j ok x => original_ordinary_whole_pre_reports_mono M virtualBlank word initial i j ok x)
    (fun i => ⟨i, original_ordinary_whole_pre_reports_cap_mask M virtualBlank word initial i⟩) q

/-- One common finite cap for the genuine whole transcript across
any finite population of fixed ordinary words. Keep strict slack
below the given whole-success probabilities; do not assume a rate
for individual reports or independence across words or reports. -/
theorem original_ordinary_standard_whole_pre_reports_common_population_cap
    {p arity U n : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ) (virtualBlank : Γ)
    (words : Fin n → Fin U → OriginalPaperParallelAction arity Γ)
    (initial : ReplayState p Q Sym) (target : ℝ≥0∞)
    (prob : ∀ i, target < originalOrdinaryStandardFair
      {x | originalOrdinaryWholePreReports M virtualBlank (words i) initial x}) :
    ∃ L, ∀ i, target < originalOrdinaryStandardFair
      {x | originalOrdinaryWholePreReportsAtCap M virtualBlank (words i) initial L x} := by
  classical
  let event (i : Fin n) (L : Nat) : Set (Nat → Bool) :=
    {x | originalOrdinaryWholePreReportsAtCap M virtualBlank (words i) initial L x}
  have incr (i : Fin n) : Monotone (event i) :=
    fun l k h x => original_ordinary_whole_pre_reports_mono M virtualBlank (words i) initial l k h x
  have exactUnion (i : Fin n) :
      {x | originalOrdinaryWholePreReports M virtualBlank (words i) initial x} = ⋃ L, event i L := by
    ext x
    rw [Set.mem_iUnion]
    change originalOrdinaryWholePreReports M virtualBlank (words i) initial x ↔
      ∃ L : Nat, originalOrdinaryWholePreReportsAtCap M virtualBlank (words i) initial L x
    exact original_ordinary_whole_pre_reports_common_cap M virtualBlank (words i) initial x
  have one (i : Fin n) : ∃ L, target < originalOrdinaryStandardFair (event i L) := by
    have paid := prob i
    rw [exactUnion i, (incr i).measure_iUnion] at paid
    by_contra denied
    have each (L : Nat) : originalOrdinaryStandardFair (event i L) ≤ target :=
      le_of_not_gt (fun h => denied ⟨L,h⟩)
    exact (not_lt_of_ge (_root_.iSup_le each)) paid
  let cap (i : Fin n) := Classical.choose (one i)
  let L := Finset.univ.sup cap
  refine ⟨L,fun i => ?_⟩
  have before : cap i ≤ L := Finset.le_sup (s := Finset.univ) (f := cap) (Finset.mem_univ i)
  exact (Classical.choose_spec (one i)).trans_le (measure_mono (incr i before))

end TwoTapes.TrailingInput
