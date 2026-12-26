module

public import TrailingOriginalStandardFairGenericValidAccuracy
public import TrailingOriginalStandardFairGenericCanonicalExpectedLower
public import TrailingOriginalGenericStoreExtendWork
public import OriginalPaperRealLogExpectedBridge

@[expose] public section

namespace TwoTapes.TrailingInput

open scoped ENNReal
open MeasureTheory TwoTapes.StagedDecoder TwoTapes.BalancedRateWindows
open TwoTapes.ReplyCutResource FairPrefixMasks FairRationalCut

/-- At one sufficiently large horizon the genuine lag model has a
valid fixed word of exactly T+1 stores actions. Its complete work on
the original stream dominates the original T-cut. The T9 real-log
scalar is applied to that same word's extended expectation. -/
theorem original_trailing_standard_valid_word_real_log_lower
    {p β c : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple (p + 1)) Sym (Fin (p + 1) → Bool))
    (T advNum advDen : Nat) (numPos : 0 < advNum) (denPos : 0 < advDen)
    (enough : originalTrailingTwoModeTCutoff p β c (originalPaperConfidenceExponent advDen) ≤ T)
    (time : 4 ≤ T)
    (initial : ReplayState p Q Sym) (zero : initial.header.ordinal = 0)
    (reset : (trailingInitial (Cmd := StoreTuple (p + 1)) initial).work.header.nextCoin = 0)
    (pTwo : 2 ≤ p)
    (blank : Sym) (controlCode : Q → BitVec c) (symbolCode : Sym → BitVec β)
    (readControl : BitVec c → Option Q) (readSymbol : BitVec β → Option Sym)
    (controlInverse : ∀ x, readControl (controlCode x) = some x)
    (symbolInverse : ∀ x, readSymbol (symbolCode x) = some x)
    (correct : OriginalTrailingStandardStoreAccuracy M initial
      (originalOrdinaryFairRationalValue (mkRat (advDen + 2 * advNum : Nat) (2 * advDen)))) :
    let g := originalPaperConfidenceExponent advDen
    let C := originalStoreCappedLedgerCoefficient p β g
    let A := (32 * (2 * p + 4)) * C
    0 < A ∧ ∃ word : Fin (T+1) → StoreTuple (p+1),
      let source := originalTrailingStoreScheduleOfWord word
      OriginalTrailingValidStoreSchedule source (T+1) ∧
      let work := originalTrailingExtendedSerialWork M source (T+1) 0 (trailingInitial initial)
      Measurable work ∧
      ENNReal.ofReal (originalPaperRealRoundRate (((T+1 : Nat) : ℝ))/(8*(A : ℝ))) ≤
        MeasureTheory.lintegral originalOrdinaryStandardFair work := by
  intro g C A
  have hg : 3 ≤ g := Nat.le_add_left 3 advDen
  obtain ⟨unitPos, hb, _, _, swing, _, _, _, _, _, _, leafDiv, queryWidth, timeFits,
    _, _, _, _, _, _, _, Fpos, Cpos, _⟩ :=
    trailing_original_paper_log_parameters p β c g T enough hg
  have Apos : 0 < A := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) Cpos
  obtain ⟨source,valid,_measurable,paid⟩ :=
    original_trailing_standard_canonical_expected_lower M T advNum advDen numPos denPos enough
      initial zero reset pTwo blank controlCode symbolCode readControl readSymbol
      controlInverse symbolInverse (by
        intro _S _D _H _N _b _half _unit _q _radius _Population x words _global _query _source v j _m _lo _truth i
        exact original_trailing_standard_accuracy_selected M initial _ correct
          T _ unitPos hb swing leafDiv queryWidth timeFits
          (TwoTapes.WindowList.originalIndexedLabels (p+1) _ _ _ _ x) words v j i)
  let ext := originalTrailingExtendStoreSchedule source T
  have extValid : OriginalTrailingValidStoreSchedule ext (T+1) :=
    original_trailing_extended_schedule_valid source T valid
  obtain ⟨word,wordEq⟩ := original_trailing_valid_schedule_is_fixed_word ext extValid
  let start := trailingInitial (Cmd := StoreTuple (p+1)) initial
  have startLe : start.work.header.ordinal ≤ T := by
    change initial.header.ordinal ≤ T
    rw [zero]
    exact Nat.zero_le _
  have workLe : MeasureTheory.lintegral originalOrdinaryStandardFair
        (originalTrailingExtendedSerialWork M source T 0 start) ≤
      MeasureTheory.lintegral originalOrdinaryStandardFair
        (originalTrailingExtendedSerialWork M ext (T+1) 0 start) :=
    MeasureTheory.lintegral_mono (original_trailing_extended_schedule_work_le M source T start startLe)
  have denom : ((32 * (2 * p + 4)) * (T.log2).log2) * C = A * (T.log2).log2 := by
    unfold A
    ac_rfl
  have dpos : 0 < A * (T.log2).log2 := by
    rw [← denom]
    exact Nat.mul_pos Fpos Cpos
  have sameBound : mkRat (T*(T.log2+1) : Nat) (2*(A*T.log2.log2)) ≤
      mkRat (T*(T.log2+1) : Nat) (A*T.log2.log2) := by
    apply original_paper_mkRat_le_of_cross _ _ _ _ (Nat.mul_pos (by decide) dpos) dpos
    have double : A*T.log2.log2 ≤ 2*(A*T.log2.log2) := by
      rw [Nat.two_mul]
      exact Nat.le_add_left _ _
    calc
      T*(T.log2+1)*(A*T.log2.log2) ≤ T*(T.log2+1)*(2*(A*T.log2.log2)) :=
        Nat.mul_le_mul_left (T*(T.log2+1)) double
      _ = 2*(A*T.log2.log2)*(T*(T.log2+1)) := Nat.mul_comm _ _
  have halfPaid : ENNReal.ofReal
      ((mkRat (T*(T.log2+1) : Nat) (2*(A*T.log2.log2)) : Rat) : ℝ) ≤
      MeasureTheory.lintegral originalOrdinaryStandardFair
        (originalTrailingExtendedSerialWork M ext (T+1) 0 start) := by
    apply le_trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr sameBound))
    change originalOrdinaryFairRationalValue (mkRat (T*(T.log2+1) : Nat) (A*T.log2.log2)) ≤ _
    rw [← denom]
    exact paid.trans workLe
  refine ⟨Apos,word,?_⟩
  rw [wordEq]
  exact ⟨extValid, original_trailing_extended_serial_work_measurable M ext (T+1) 0 start,
    original_paper_real_log_lower_of_rational_expected T A time Apos _ halfPaid⟩

end TwoTapes.TrailingInput
