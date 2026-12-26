module

public import TrailingOriginalOrdinaryStandardFairWorkExpectation
public import TrailingOriginalOrdinaryStandardFairReportLaw
public import TrailingOriginalOrdinaryStandardFairUniqueness
public import TrailingOriginalPaperPhysicalOrdinaryFiniteWordCuts
public import TrailingOriginalPaperPhysicalOrdinarySupportedScheduleLower
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

/-! The exact original ordinary externally specified T+1 action-word
lower bound under ordinary standard fair-bit probability and standard
extended expected work. -/

namespace TwoTapes.TrailingInput

open scoped ENNReal
open MeasureTheory TwoTapes.StagedDecoder FairPrefixMasks FairRationalCut

private theorem original_ordinary_real_threshold_le_of_tests
    (a : Rat) (e : ℝ≥0∞)
    (tests : ∀ q : Rat, 0 ≤ q → q < a → originalOrdinaryFairRationalValue q < e) :
    originalOrdinaryFairRationalValue a ≤ e := by
  by_contra denied
  have below : e < originalOrdinaryFairRationalValue a := lt_of_not_ge denied
  have finite : e ≠ ⊤ := ne_of_lt (lt_of_lt_of_le below le_top)
  have gap : e.toReal < (a : ℝ) :=
    (ENNReal.lt_ofReal_iff_toReal_lt finite).mp below
  obtain ⟨q,lo,hi⟩ := exists_rat_btwn gap
  have nonnegReal : 0 ≤ (q : ℝ) :=
    le_of_lt (lt_of_le_of_lt ENNReal.toReal_nonneg lo)
  have nonneg : 0 ≤ q := Rat.cast_nonneg.mp nonnegReal
  have belowA : q < a := Rat.cast_lt.mp hi
  have impossible : (q : ℝ) < e.toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal nonnegReal finite).mp (tests q nonneg belowA)
  exact (not_lt_of_ge lo.le) impossible

private theorem original_ordinary_mass_bound_lower
    (threshold q : Rat) (mass : ℝ≥0∞)
    (correct : originalOrdinaryFairRationalValue threshold ≤ mass) (below : q < threshold) :
    originalOrdinaryStandardLower mass q := by
  by_cases neg : q < 0
  · exact Or.inl neg
  · have nonneg : 0 ≤ (q : ℝ) := Rat.cast_nonneg.mpr (le_of_not_gt neg)
    have paid : originalOrdinaryFairRationalValue q < originalOrdinaryFairRationalValue threshold :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg nonneg).mpr (Rat.cast_lt.mpr below)
    exact Or.inr (paid.trans_le correct)

/-- The expected work semantics is independent of how the same
actual fair product measure is presented. No alternate law is used. -/
theorem original_ordinary_standard_expected_representation
    (ν : Measure (Nat → Bool))
    (fair : ∀ (s : Nat → Bool) (n : Nat),
      ν (originalOrdinaryMaskSet (prefixMask s n 0)) =
        originalOrdinaryFairRationalValue (mkRat 1 (2^n)))
    (cost : (Nat → Bool) → ℝ≥0∞) :
    MeasureTheory.lintegral ν cost =
      MeasureTheory.lintegral originalOrdinaryStandardFair cost := by
  rw [original_ordinary_standard_fair_unique ν fair]

/-- Actual ordinary whole pre-report accuracy for every fixed T+1
action word at the stated conventional fair probability implies
one fixed original word with the explicit checked half-log lower bound
on standard extended expected non-intake work. -/
theorem trailing_original_paper_standard_ordinary_actual_expected_lower
    {p arity β c : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (more : p < arity)
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ) (encode : Bool → Γ)
    (distinct : encode false ≠ encode true) (virtualBlank : Γ)
    (T advNum advDen : Nat) (numPos : 0 < advNum) (denPos : 0 < advDen)
    (enough : originalTrailingTwoModeTCutoff p β ((c+2)+2*(p+1))
      (originalPaperConfidenceExponent advDen) ≤ T)
    (large :
      let A := (32 * (2 * p + 4)) *
        originalStoreCappedLedgerCoefficient p β (originalPaperConfidenceExponent advDen)
      2 ^ (2 ^ max 4 (2 * A)) ≤ T)
    (pTwo : 2 ≤ p) (initialState : Q) (physicalBlank : Sym)
    (controlCode : OriginalPaperOrdinaryHeldControl arity Q Γ → BitVec c)
    (symbolCode : Sym → BitVec β)
    (readControl : BitVec c → Option (OriginalPaperOrdinaryHeldControl arity Q Γ))
    (readSymbol : BitVec β → Option Sym)
    (controlInverse : ∀ x, readControl (controlCode x) = some x)
    (symbolInverse : ∀ x, readSymbol (symbolCode x) = some x)
    (correctEveryWord :
      ∀ (word : Fin (T+1) → OriginalPaperParallelAction arity Γ) (r : Fin (T+1)),
        originalOrdinaryFairRationalValue (mkRat (advDen + 2*advNum : Nat) (2*advDen)) ≤
          originalOrdinaryStandardFair {x | ∃ L,
            OriginalPaperOrdinaryPreReportEvent M virtualBlank
              (originalPaperScheduleOfFiniteActionWord word)
              (originalPaperOrdinaryBlank (p := p) initialState physicalBlank) r.val L x}) :
    let g := originalPaperConfidenceExponent advDen
    let C := originalStoreCappedLedgerCoefficient p β g
    let A := (32 * (2 * p + 4)) * C
    ∃ word : Fin (T+1) → OriginalPaperParallelAction arity Γ,
      (word ⟨T,Nat.lt_succ_self T⟩ = fun _ => (virtualBlank,.stay)) ∧
      let D := originalOrdinaryExtendedActionWork M
        (originalPaperScheduleOfFiniteActionWord word)
        (originalPaperOrdinaryBlank (p := p) initialState physicalBlank) (T+1) 0
      Measurable D ∧
        originalOrdinaryFairRationalValue (mkRat (T * (T.log2 + 1) : Nat)
          (2 * (A * (T.log2).log2))) ≤ MeasureTheory.lintegral originalOrdinaryStandardFair D := by
  intro g C A
  let start := originalPaperOrdinaryBlank (p := p) initialState physicalBlank
  have timeZero : start.header.ordinal = 0 := rfl
  let accuracy := mkRat (advDen + 2*advNum : Nat) (2*advDen)
  have literalCorrect (word : Fin (T+1) → OriginalPaperParallelAction arity Γ)
      (r : Fin (T+1)) (q : Rat) (below : q < accuracy) :
      (rationalMaskOuterCost (fun x => ∃ L,
        OriginalPaperOrdinaryPreReportEvent M virtualBlank
          (originalPaperScheduleOfFiniteActionWord word) start r.val L x)).lower q := by
    apply (original_ordinary_standard_pre_report_lower_iff M virtualBlank
      (originalPaperScheduleOfFiniteActionWord word) start r.val q).2
    exact original_ordinary_mass_bound_lower accuracy q _ (correctEveryWord word r) below
  have supported :=
    trailing_original_paper_physical_ordinary_supported_schedule_lower more M encode distinct
      virtualBlank T advNum advDen numPos denPos enough large pTwo initialState physicalBlank
      controlCode symbolCode readControl readSymbol controlInverse symbolInverse (by
        intro source supplied d inside q below
        exact original_paper_ordinary_raw_report_cut_of_finite_words
          M encode virtualBlank start timeZero T source supplied accuracy literalCorrect
          d inside q below)
  obtain ⟨positive, source, supplied, paid⟩ := supported
  let threshold := mkRat (T * (T.log2 + 1) : Nat) (2 * (A * (T.log2).log2))
  obtain ⟨word,dummy,measurable,tests⟩ :=
    original_ordinary_standard_work_of_supplied_prefix M encode virtualBlank start timeZero T
      positive source supplied threshold paid
  exact ⟨word,dummy,measurable,original_ordinary_real_threshold_le_of_tests threshold _ tests⟩

end TwoTapes.TrailingInput
