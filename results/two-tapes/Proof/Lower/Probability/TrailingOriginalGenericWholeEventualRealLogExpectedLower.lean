module

public import TrailingOriginalGenericWholeStoreRealLogLower
public import OriginalPaperNaturalLogEnvelope

@[expose] public section

namespace TwoTapes.TrailingInput

open scoped ENNReal
open MeasureTheory TwoTapes.StagedDecoder TwoTapes.ReplyCutResource FairRationalCut

/-- Separate success convention from Section 7: a fixed positive
chance of the entire transcript being correct, however small, on
every valid fixed word. No pointwise one-half premise is inferred.
The actual Appendix B lag, word and standard extended work are the
same as in the pointwise theorem. -/
theorem original_trailing_whole_eventual_real_log_expected_lower
    {p β c : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple (p+1)) Sym (Fin (p+1) → Bool))
    (pTwo : 2 ≤ p) (initialState : Q) (blank : Sym)
    (controlCode : Q → BitVec c) (symbolCode : Sym → BitVec β)
    (readControl : BitVec c → Option Q) (readSymbol : BitVec β → Option Sym)
    (controlInverse : ∀ x, readControl (controlCode x) = some x)
    (symbolInverse : ∀ x, readSymbol (symbolCode x) = some x)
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
  let g := originalPaperConfidenceExponent den
  let G := 2^g
  let factor := 2*(G-1)
  have hg : 3 ≤ g := Nat.le_add_left 3 den
  have gpow : g < G := Nat.lt_pow_self (n := g) (a := 2) Nat.one_lt_two
  have gexact : g = den + 3 := rfl
  have dlt : den < factor := by unfold factor; omega
  have factorPos : 0 < factor := Nat.lt_trans denPos dlt
  have greater : factor ≤ num * factor := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right factor numPos
  have reciprocal : mkRat (1 : Nat) factor < mkRat num den :=
    original_paper_mkRat_lt_of_cross 1 factor num den factorPos denPos
      (by simpa only [Nat.one_mul] using Nat.lt_of_lt_of_le dlt greater)
  have nonnegRat : (0 : Rat) ≤ mkRat (1 : Nat) factor := by
    have compare := original_paper_mkRat_le_of_cross 0 1 1 factor (by decide) factorPos (by simp)
    have nz : mkRat (0 : Nat) 1 = (0 : Rat) := rfl
    rw [nz] at compare
    exact compare
  have smaller : originalOrdinaryFairRationalValue (mkRat (1 : Nat) factor) < ENNReal.ofReal ψ := by
    change ENNReal.ofReal (((mkRat (1 : Nat) factor) : Rat) : ℝ) < ENNReal.ofReal ψ
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Rat.cast_nonneg.mpr nonnegRat)).mpr
    rw [repr] at reciprocal
    exact lt_trans (Rat.cast_lt.mpr reciprocal) qψ
  let A := (32*(2*p+4)) * originalStoreCappedLedgerCoefficient p β g
  have Apos : 0 < A := original_paper_real_log_ledger_factor_pos p β g
    (Nat.le_trans (by decide : 1 ≤ 3) hg)
  let cut := originalTrailingTwoModeTCutoff p β c g
  let U0 := max 4 (max cut 0) + 1
  let start : ReplayState p Q Sym := ⟨⟨initialState,fun _ => 0,0,0⟩,fun _ => some blank⟩
  refine ⟨A,U0,Apos,?_⟩
  intro U ready
  obtain ⟨T,rfl,time,enough,_⟩ := original_paper_external_log_horizon cut 0 U ready
  have fixedJoint (word : Fin T → StoreTuple (p+1)) :
      let source := originalTrailingStoreScheduleOfWord word
      OriginalTrailingValidStoreSchedule source T →
      originalOrdinaryFairRationalValue (mkRat (1 : Nat) factor) <
        originalOrdinaryStandardFair {bits | ∃ L, originalTrailingWholeStoreAtCap M source start T L bits} :=
    fun valid => smaller.trans_le (joint T word valid)
  obtain ⟨_pos,word,valid,measurable,paid⟩ :=
    original_trailing_whole_store_real_log_lower M T g hg enough time start rfl rfl pTwo
      blank controlCode symbolCode readControl readSymbol controlInverse symbolInverse fixedJoint
  exact ⟨word,valid,measurable,paid⟩

end TwoTapes.TrailingInput
