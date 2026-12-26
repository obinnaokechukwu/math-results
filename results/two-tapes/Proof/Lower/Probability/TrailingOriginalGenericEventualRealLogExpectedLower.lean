module

public import TrailingOriginalGenericValidWordRealLogLower
public import OriginalPaperNaturalLogEnvelope

@[expose] public section

namespace TwoTapes.TrailingInput

open scoped ENNReal
open MeasureTheory TwoTapes.StagedDecoder TwoTapes.ReplyCutResource FairPrefixMasks FairRationalCut

/-- Correctness on every actual valid fixed finite store word implies
the identical schedule formulation, not a stronger oracle hypothesis. -/
theorem original_trailing_accuracy_of_all_valid_words
    {p κ : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool))
    (initial : ReplayState p Q Sym) (accuracy : ℝ≥0∞)
    (correct : ∀ U (word : Fin U → StoreTuple κ),
      let source := originalTrailingStoreScheduleOfWord word
      OriginalTrailingValidStoreSchedule source U →
      ∀ d cmd, d < U → source d = some cmd →
        accuracy ≤ originalOrdinaryStandardFair {bits | ∃ L,
          pureSerialObservedCorrectEvent M
            ⟨source,d,trailingInitial initial,fun i =>
              originalVirtualStoreLogicalReply (cmd i)
                (originalTrailingStoreStackAt source i d)⟩ L bits}) :
    OriginalTrailingStandardStoreAccuracy M initial accuracy := by
  intro U source valid d cmd inside actual
  obtain ⟨word,eq⟩ := original_trailing_valid_schedule_is_fixed_word source valid
  have bound := correct U word
  rw [eq] at bound
  exact bound valid d cmd inside actual

/-- Appendix B, genuine arbitrary lag controller on p work tapes.
For each sufficiently large actual external length U, one valid fixed
word has at least the literal shifted binary-log rate, divided by a
single positive constant. Noncompletion has infinite work. The
standard measure and actual serial run are unchanged. -/
theorem original_trailing_eventual_real_log_expected_lower
    {p β c : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple (p+1)) Sym (Fin (p+1) → Bool))
    (pTwo : 2 ≤ p) (initialState : Q) (blank : Sym)
    (controlCode : Q → BitVec c) (symbolCode : Sym → BitVec β)
    (readControl : BitVec c → Option Q) (readSymbol : BitVec β → Option Sym)
    (controlInverse : ∀ x, readControl (controlCode x) = some x)
    (symbolInverse : ∀ x, readSymbol (symbolCode x) = some x)
    (ψ : ℝ) (positive : 0 < ψ)
    (correct :
      let start : ReplayState p Q Sym := ⟨⟨initialState,fun _ => 0,0,0⟩,fun _ => some blank⟩
      ∀ U (word : Fin U → StoreTuple (p+1)),
        let source := originalTrailingStoreScheduleOfWord word
        OriginalTrailingValidStoreSchedule source U →
        ∀ d cmd, d < U → source d = some cmd →
          ENNReal.ofReal ((1 : ℝ)/2+ψ) ≤ originalOrdinaryStandardFair {bits | ∃ L,
            pureSerialObservedCorrectEvent M
              ⟨source,d,trailingInitial start,fun i =>
                originalVirtualStoreLogicalReply (cmd i)
                  (originalTrailingStoreStackAt source i d)⟩ L bits}) :
    ∃ A U0 : Nat, 0 < A ∧ ∀ U : Nat, U0 ≤ U →
      ∃ word : Fin U → StoreTuple (p+1),
        let source := originalTrailingStoreScheduleOfWord word
        let start : ReplayState p Q Sym := ⟨⟨initialState,fun _ => 0,0,0⟩,fun _ => some blank⟩
        OriginalTrailingValidStoreSchedule source U ∧
        let work := originalTrailingExtendedSerialWork M source U 0 (trailingInitial start)
        Measurable work ∧
        ENNReal.ofReal (originalPaperRealRoundRate (U : ℝ)/(8*(A : ℝ))) ≤
          MeasureTheory.lintegral originalOrdinaryStandardFair work := by
  obtain ⟨q,q0,qψ⟩ := exists_rat_btwn positive
  have numNatEq : ((q.num.natAbs : Nat) : Int) = q.num :=
    Int.natAbs_of_nonneg (Rat.num_pos.mpr (Rat.cast_pos.mp q0)).le
  let num := q.num.natAbs
  let den := q.den
  have numPos : 0 < num := by
    have npos : 0 < q.num := Rat.num_pos.mpr (Rat.cast_pos.mp q0)
    change 0 < q.num.natAbs
    omega
  have denPos : 0 < den := Nat.pos_of_ne_zero q.den_nz
  have repr : mkRat num den = q := by
    change mkRat (↑q.num.natAbs : Int) q.den = q
    rw [numNatEq, Rat.mkRat_self]
  have denReal : (den : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr denPos)
  have twoReal : (2 : ℝ) ≠ 0 := ne_of_gt zero_lt_two
  have denTwice : ((2*den : Nat) : ℝ) ≠ 0 := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact mul_ne_zero twoReal denReal
  have accuracyNumerator : (((den+2*num : Nat) : Int) : ℝ) = (den : ℝ) + 2*(num : ℝ) := by
    rw [Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have accuracyDenominator : ((2*den : Nat) : ℝ) = 2*(den : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
  have accuracyCast : ((mkRat (den+2*num : Nat) (2*den) : Rat) : ℝ) =
      (1 : ℝ)/2 + (q : ℝ) := by
    calc
      _ = (((den+2*num : Nat) : Int) : ℝ)/((2*den : Nat) : ℝ) :=
        Rat.cast_mkRat_of_ne_zero _ denTwice
      _ = ((den : ℝ) + 2*(num : ℝ))/(2*(den : ℝ)) := by rw [accuracyNumerator, accuracyDenominator]
      _ = (den : ℝ)/(2*(den : ℝ)) + (2*(num : ℝ))/(2*(den : ℝ)) := by rw [add_div]
      _ = (1 : ℝ)/2 + (q : ℝ) := by
        have left : (den : ℝ)/(2*(den : ℝ))=(1 : ℝ)/2 := calc
          _ = (1*(den : ℝ))/(2*(den : ℝ)) := by rw [one_mul]
          _ = _ := mul_div_mul_right 1 2 denReal
        have right : (2*(num : ℝ))/(2*(den : ℝ))=(q : ℝ) := calc
          _ = (num : ℝ)/(den : ℝ) := mul_div_mul_left _ _ twoReal
          _ = (mkRat num den : Rat) := by rw [Rat.cast_mkRat_of_ne_zero _ denReal, Int.cast_natCast]
          _ = _ := congrArg (fun x : Rat => (x : ℝ)) repr
        rw [left,right]
  let g := originalPaperConfidenceExponent den
  let C := originalStoreCappedLedgerCoefficient p β g
  let A := (32 * (2*p+4)) * C
  have gPos : 1 ≤ g := Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_add_left 3 den)
  have Apos : 0 < A := original_paper_real_log_ledger_factor_pos p β g gPos
  let cut := originalTrailingTwoModeTCutoff p β c g
  let U0 := max 4 (max cut 0) + 1
  let start : ReplayState p Q Sym := ⟨⟨initialState,fun _ => 0,0,0⟩,fun _ => some blank⟩
  have rawOK : OriginalTrailingStandardStoreAccuracy M start
      (ENNReal.ofReal ((1 : ℝ)/2+ψ)) := original_trailing_accuracy_of_all_valid_words M start _ correct
  have rationalOK : OriginalTrailingStandardStoreAccuracy M start
      (originalOrdinaryFairRationalValue (mkRat (den+2*num : Nat) (2*den))) := by
    intro U source valid d cmd inside actual
    have bound : originalOrdinaryFairRationalValue (mkRat (den+2*num : Nat) (2*den)) ≤
        ENNReal.ofReal ((1 : ℝ)/2+ψ) := by
      change ENNReal.ofReal (((mkRat (den+2*num : Nat) (2*den)) : Rat) : ℝ) ≤ _
      rw [accuracyCast]
      have advantage : (1 : ℝ)/2 + (q : ℝ) ≤ (1 : ℝ)/2 + ψ := calc
        _ = (q : ℝ) + (1 : ℝ)/2 := add_comm _ _
        _ ≤ ψ + (1 : ℝ)/2 := add_le_add_left qψ.le _
        _ = _ := add_comm _ _
      exact ENNReal.ofReal_le_ofReal advantage
    exact bound.trans (rawOK U source valid d cmd inside actual)
  refine ⟨A,U0,Apos,?_⟩
  intro U ready
  obtain ⟨T,rfl,time,enough,_⟩ := original_paper_external_log_horizon cut 0 U ready
  obtain ⟨_positive,word,valid,measurable,paid⟩ :=
    original_trailing_standard_valid_word_real_log_lower M T num den numPos denPos enough time
      start rfl rfl pTwo blank controlCode symbolCode readControl readSymbol controlInverse
      symbolInverse rationalOK
  exact ⟨word,valid,measurable,paid⟩

end TwoTapes.TrailingInput
