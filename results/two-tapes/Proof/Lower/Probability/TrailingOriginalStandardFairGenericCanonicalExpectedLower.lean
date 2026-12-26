module

public import TrailingOriginalPaperFairStrongLogLower
public import TrailingOriginalGenericValidStoreSchedule
public import TrailingOriginalStandardFairGenericTrailingCaps
public import TrailingOriginalStandardFairGenericSerialMeasurability

@[expose] public section

namespace TwoTapes.TrailingInput

open scoped ENNReal
open MeasureTheory TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.BalancedRateWindows
open TwoTapes.WindowList TwoTapes.FixedGridRareArithmetic FairPrefixMasks FairRationalCut

theorem original_trailing_standard_threshold_le
    (a : Rat) (E : ℝ≥0∞)
    (tests : ∀ q : Rat, 0 ≤ q → q < a → originalOrdinaryFairRationalValue q < E) :
    originalOrdinaryFairRationalValue a ≤ E := by
  by_contra denied
  have below : E < originalOrdinaryFairRationalValue a := lt_of_not_ge denied
  have finite : E ≠ ⊤ := ne_of_lt (lt_of_lt_of_le below le_top)
  have gap : E.toReal < (a : ℝ) := (ENNReal.lt_ofReal_iff_toReal_lt finite).mp below
  obtain ⟨q,lo,hi⟩ := exists_rat_btwn gap
  have nonnegReal : 0 ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt ENNReal.toReal_nonneg lo)
  have nonneg : 0 ≤ q := Rat.cast_nonneg.mp nonnegReal
  have belowA : q < a := Rat.cast_lt.mp hi
  have impossible : (q : ℝ) < E.toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal nonnegReal finite).mp (tests q nonneg belowA)
  exact (not_lt_of_ge lo.le) impossible

/-- The actual Appendix B trailing-store machine, with the standard
measure, one fixed original supported schedule and actual extended
work. The correctness input uses precisely the selected true reports
of the original canonical family, and nothing about rare columns. -/
theorem original_trailing_standard_canonical_expected_lower
    {p β c : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple (p + 1)) Sym (Fin (p + 1) → Bool))
    (T advNum advDen : Nat) (numPos : 0 < advNum) (denPos : 0 < advDen)
    (enough : originalTrailingTwoModeTCutoff p β c (originalPaperConfidenceExponent advDen) ≤ T)
    (initial : ReplayState p Q Sym) (zero : initial.header.ordinal = 0)
    (reset : (trailingInitial (Cmd := StoreTuple (p + 1)) initial).work.header.nextCoin = 0)
    (pTwo : 2 ≤ p)
    (blank : Sym) (controlCode : Q → BitVec c) (symbolCode : Sym → BitVec β)
    (readControl : BitVec c → Option Q) (readSymbol : BitVec β → Option Sym)
    (controlInverse : ∀ x, readControl (controlCode x) = some x)
    (symbolInverse : ∀ x, readSymbol (symbolCode x) = some x)
    (correct :
      let S := horizonS T
      let D := 2 ^ ceilBinaryLog S
      let H := lowerDepth S p
      let N := 2 ^ S
      let b := branching p D
      let half := b / 2
      let unit := (2 ^ lowerLeafExponent S p) / (4 * b)
      let q := (2 * half) * unit
      let radius := labelRadius p D
      let Population := OriginalDataLabelPopulation (p + 1) half radius H N
      ∀ x : Fin (Fintype.card Population),
        let words := originalIndexedData (p + 1) half radius H N x
        let global := samplePopTable unit (originalIndexedLabels (p + 1) half radius H N x)
        let query := sourceLeafCommand global N (4 * q)
        let source := paperBinaryStoreCommands N T words query
        ∀ (v : Parent (2 * half) H) (j : Fin (2 * half)),
          let m := childWidth (2 * half) H (4 * q) v.1
          let lo := parentStart (2 * half) H (4 * q) N v + j.val * m
          let truth := sourceTrueSelectedTuple q (m / 64) query N lo (fun i => List.ofFn (words i))
          ∀ i : Fin (m / 64),
            originalOrdinaryFairRationalValue (mkRat (advDen + 2 * advNum : Nat) (2 * advDen)) ≤
              originalOrdinaryStandardFair {bits | ∃ L, pureSerialObservedCorrectEvent M
                ⟨source, trailingSelectedAbsoluteOrdinal lo q (m / 64) i,
                  trailingInitial initial, truth i⟩ L bits}) :
    let g := originalPaperConfidenceExponent advDen
    let C := originalStoreCappedLedgerCoefficient p β g
    let F := (32 * (2 * p + 4)) * (T.log2).log2
    ∃ source : CommandSchedule (StoreTuple (p+1)),
      OriginalTrailingValidStoreSchedule source T ∧
      let work := originalTrailingExtendedSerialWork M source T 0 (trailingInitial initial)
      Measurable work ∧
        originalOrdinaryFairRationalValue (mkRat (T * (T.log2 + 1) : Nat) (F * C)) ≤
          MeasureTheory.lintegral originalOrdinaryStandardFair work := by
  intro g C F
  have lower := trailing_original_paper_fair_strong_log_lower_of_positive_advantage
    M T advNum advDen numPos denPos enough initial zero reset pTwo blank
    controlCode symbolCode readControl readSymbol controlInverse symbolInverse (by
      intro _S _D _H _N _b _half _unit _q _radius _Population x _words _global _query _source v j _m _lo _truth i t below
      have mass := correct x v j i
      apply (original_trailing_standard_correct_lower_iff M _ t).mpr
      by_cases neg : t < 0
      · exact Or.inl neg
      · exact Or.inr (((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
          (Rat.cast_nonneg.mpr (le_of_not_gt neg))).mpr (Rat.cast_lt.mpr below)).trans_le mass))
  obtain ⟨x,paid⟩ := lower
  let S := horizonS T
  let N := 2 ^ S
  let D := 2 ^ ceilBinaryLog S
  let H := lowerDepth S p
  let half := branching p D / 2
  let unit := (2 ^ lowerLeafExponent S p) / (4 * branching p D)
  let q := (2*half)*unit
  let radius := labelRadius p D
  let words := originalIndexedData (p+1) half radius H N x
  let global := samplePopTable unit (originalIndexedLabels (p+1) half radius H N x)
  let query := sourceLeafCommand global N (4*q)
  let source := paperBinaryStoreCommands N T words query
  have hg : 3 ≤ g := Nat.le_add_left 3 advDen
  obtain ⟨unitPos, hb, _, _, swing, _, _, _, _, _, _, _, queryWidth, _, _⟩ :=
    trailing_original_paper_log_parameters p β c g T enough hg
  have leafPos : 0 < 4*q := Nat.mul_pos (by decide) (Nat.mul_pos hb unitPos)
  have extent : (4*q) * (2*half)^H = N := (Nat.mul_comm _ _).trans queryWidth
  have valid : OriginalTrailingValidStoreSchedule source T :=
    original_trailing_canonical_schedule_valid T unit
      (originalIndexedLabels (p+1) half radius H N x) words
      (Nat.two_pow_pos S) leafPos extent swing
  refine ⟨source, valid, original_trailing_extended_serial_work_measurable M source T 0
    (trailingInitial initial), ?_⟩
  apply original_trailing_standard_threshold_le
  intro t nonneg below
  exact original_trailing_standard_serial_work_tail_lower M source T 0 (trailingInitial initial)
      t nonneg (paid t below)

end TwoTapes.TrailingInput
