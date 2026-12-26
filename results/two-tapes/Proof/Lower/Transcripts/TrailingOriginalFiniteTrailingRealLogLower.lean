module

public import TrailingOriginalFiniteAlphabetBitVecRetraction
public import TrailingOriginalGenericEventualRealLogExpectedLower
public import TrailingOriginalGenericWholeEventualRealLogExpectedLower

@[expose] public section

namespace TwoTapes.TrailingInput

open scoped ENNReal
open MeasureTheory TwoTapes.StagedDecoder TwoTapes.ReplyCutResource FairPrefixMasks FairRationalCut

theorem original_trailing_eventual_real_log_expected_lower_of_finite
    {p : Nat} {Q Sym : Type} [Finite Q] [Finite Sym]
    (M : TrailingMachine p Q (StoreTuple (p+1)) Sym (Fin (p+1) → Bool))
    (pTwo : 2 ≤ p) (initialState : Q) (blank : Sym)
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
  obtain ⟨c,controlCode,readControl,controlInverse⟩ :=
    original_finite_alphabet_has_bitvec_retraction Q
  obtain ⟨β,symbolCode,readSymbol,symbolInverse⟩ :=
    original_finite_alphabet_has_bitvec_retraction Sym
  exact original_trailing_eventual_real_log_expected_lower (c := c) (β := β)
    M pTwo initialState blank controlCode symbolCode readControl readSymbol
    controlInverse symbolInverse ψ positive correct

theorem original_trailing_whole_eventual_real_log_expected_lower_of_finite
    {p : Nat} {Q Sym : Type} [Finite Q] [Finite Sym]
    (M : TrailingMachine p Q (StoreTuple (p+1)) Sym (Fin (p+1) → Bool))
    (pTwo : 2 ≤ p) (initialState : Q) (blank : Sym)
    (ψ : ℝ) (positive : 0 < ψ)
    (joint :
      let start : ReplayState p Q Sym := ⟨⟨initialState,fun _ => 0,0,0⟩,fun _ => some blank⟩
      ∀ U (word : Fin U → StoreTuple (p+1)),
        let source := originalTrailingStoreScheduleOfWord word
        OriginalTrailingValidStoreSchedule source U →
        ENNReal.ofReal ψ ≤ originalOrdinaryStandardFair {bits | ∃ L,
          originalTrailingWholeStoreAtCap M source start U L bits}) :
    ∃ A U0 : Nat, 0 < A ∧ ∀ U : Nat, U0 ≤ U →
      ∃ word : Fin U → StoreTuple (p+1),
        let source := originalTrailingStoreScheduleOfWord word
        let start : ReplayState p Q Sym := ⟨⟨initialState,fun _ => 0,0,0⟩,fun _ => some blank⟩
        OriginalTrailingValidStoreSchedule source U ∧
        let work := originalTrailingExtendedSerialWork M source U 0 (trailingInitial start)
        Measurable work ∧
        ENNReal.ofReal (originalPaperRealRoundRate (U : ℝ)/(8*(A : ℝ))) ≤
          MeasureTheory.lintegral originalOrdinaryStandardFair work := by
  obtain ⟨c,controlCode,readControl,controlInverse⟩ :=
    original_finite_alphabet_has_bitvec_retraction Q
  obtain ⟨β,symbolCode,readSymbol,symbolInverse⟩ :=
    original_finite_alphabet_has_bitvec_retraction Sym
  exact original_trailing_whole_eventual_real_log_expected_lower (c := c) (β := β)
    M pTwo initialState blank controlCode symbolCode readControl readSymbol
    controlInverse symbolInverse ψ positive joint

end TwoTapes.TrailingInput
