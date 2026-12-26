module

public import TrailingOriginalPaperStandardOrdinaryActualExpectedLower
public import OriginalPaperRealLogExpectedBridge

@[expose] public section

/-! The original ordinary wide simulator, with the manuscript's
actual eventual real-log lower bound under pointwise report accuracy. -/
namespace TwoTapes.TrailingInput

open scoped ENNReal
open MeasureTheory TwoTapes.StagedDecoder TwoTapes.BalancedRateWindows
open TwoTapes.ReplyCutResource

theorem trailing_original_paper_pointwise_eventual_real_log_expected_lower
    {p arity β c : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (more : p < arity) (pTwo : 2 ≤ p)
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ)
    (encode : Bool → Γ) (distinct : encode false ≠ encode true) (blank : Γ)
    (initialState : Q) (physicalBlank : Sym)
    (controlCode : OriginalPaperOrdinaryHeldControl arity Q Γ → BitVec c)
    (symbolCode : Sym → BitVec β)
    (readControl : BitVec c → Option (OriginalPaperOrdinaryHeldControl arity Q Γ))
    (readSymbol : BitVec β → Option Sym)
    (controlInverse : ∀ x, readControl (controlCode x) = some x)
    (symbolInverse : ∀ x, readSymbol (symbolCode x) = some x)
    (ψ : ℝ) (positive : 0 < ψ)
    (pointwiseSuccess : ∀ (U : Nat) (word : Fin U → OriginalPaperParallelAction arity Γ)
      (i : Fin U),
      ENNReal.ofReal ((1 : ℝ)/2 + ψ) ≤ originalOrdinaryStandardFair {x | ∃ L,
        OriginalPaperOrdinaryPreReportEvent M blank
          (originalPaperScheduleOfFiniteActionWord word)
          (originalPaperOrdinaryBlank (p := p) initialState physicalBlank) i.val L x}) :
    ∃ A U0 : Nat, 0 < A ∧ ∀ U : Nat, U0 ≤ U →
      ∃ word : Fin U → OriginalPaperParallelAction arity Γ,
        (∀ i : Fin U, i.val + 1 = U → word i = (fun _ => (blank,.stay))) ∧
        let elapsed := originalOrdinaryExtendedActionWork M
          (originalPaperScheduleOfFiniteActionWord word)
          (originalPaperOrdinaryBlank (p := p) initialState physicalBlank) U 0
        Measurable elapsed ∧
          ENNReal.ofReal (originalPaperRealRoundRate (U : ℝ) / (8*(A : ℝ))) ≤
            MeasureTheory.lintegral originalOrdinaryStandardFair elapsed := by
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
  have accuracyNumerator : (((den+2*num : Nat) : Int) : ℝ) =
      (den : ℝ) + 2*(num : ℝ) := by
    rw [Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have accuracyDenominator : ((2*den : Nat) : ℝ) = 2*(den : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
  have accuracyCast : ((mkRat (den+2*num : Nat) (2*den) : Rat) : ℝ) =
      (1 : ℝ)/2 + (q : ℝ) := by
    calc
      _ = (((den+2*num : Nat) : Int) : ℝ)/((2*den : Nat) : ℝ) :=
        Rat.cast_mkRat_of_ne_zero _ denTwice
      _ = (den : ℝ)/(2*(den : ℝ)) +
          (2*(num : ℝ))/(2*(den : ℝ)) := by
        rw [accuracyNumerator, accuracyDenominator, add_div]
      _ = (1 : ℝ)/2 + (q : ℝ) := by
        have left : (den : ℝ)/(2*(den : ℝ))=(1 : ℝ)/2 := calc
          _ = (1*(den : ℝ))/(2*(den : ℝ)) := by rw [one_mul]
          _ = _ := mul_div_mul_right 1 2 denReal
        have right : (2*(num : ℝ))/(2*(den : ℝ))=(q : ℝ) := calc
          _ = (num : ℝ)/(den : ℝ) := mul_div_mul_left _ _ twoReal
          _ = (mkRat num den : ℝ) := by
            rw [Rat.cast_mkRat_of_ne_zero _ denReal, Int.cast_natCast]
          _ = _ := congrArg (fun x : Rat => (x : ℝ)) repr
        rw [left,right]
  let g : Nat := FairRationalCut.originalPaperConfidenceExponent den
  let C := originalStoreCappedLedgerCoefficient p β g
  let A : Nat := (32 * (2 * p + 4)) * C
  have hg : 3 ≤ g := Nat.le_add_left 3 den
  have twoPow : 2 ≤ 2 ^ g := calc
    2 = 2 ^ (1 : Nat) := rfl
    _ ≤ 2 ^ g := Nat.pow_le_pow_right (by decide) (by omega)
  have Cpos : 0 < C := by
    have first : 0 < 2 * (2 ^ g - 1) :=
      Nat.mul_pos (by decide) (Nat.sub_pos_of_lt (by omega))
    change 0 < 4 * (2 * (2 ^ g - 1)) *
      (2 + ((4 * (512 * (2 ^ g) ^ 2)) * (p * β + 1)) * p)
    exact Nat.mul_pos (Nat.mul_pos (by decide) first) (by omega)
  have Apos : 0 < A :=
    Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) Cpos
  let cut := originalTrailingTwoModeTCutoff p β ((c+2)+2*(p+1)) g
  let large := (2 : Nat) ^ (2 ^ max 4 (2*A))
  let U0 := max cut (max large 4) + 1
  refine ⟨A,U0,Apos,?_⟩
  intro U Ularge
  cases U with
  | zero =>
      have impossible : 0 < U0 := Nat.succ_pos _
      exact False.elim (Nat.not_le_of_gt impossible Ularge)
  | succ T =>
      have settled : max cut (max large 4) ≤ T := Nat.le_of_succ_le_succ Ularge
      have enough : cut ≤ T := Nat.le_trans (Nat.le_max_left _ _) settled
      have huge : large ≤ T :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) settled)
      have time : 4 ≤ T :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) settled)
      have rationalSuccess (word : Fin (T+1) → OriginalPaperParallelAction arity Γ)
          (i : Fin (T+1)) :
          originalOrdinaryFairRationalValue (mkRat (den+2*num : Nat) (2*den)) ≤
            originalOrdinaryStandardFair {x | ∃ L,
              OriginalPaperOrdinaryPreReportEvent M blank
                (originalPaperScheduleOfFiniteActionWord word)
                (originalPaperOrdinaryBlank (p := p) initialState physicalBlank) i.val L x} := by
        change ENNReal.ofReal (((mkRat (den+2*num : Nat) (2*den)) : Rat) : ℝ) ≤ _
        rw [accuracyCast]
        have advantage : (1 : ℝ)/2 + (q : ℝ) ≤ (1 : ℝ)/2 + ψ := calc
          _ = (q : ℝ) + (1 : ℝ)/2 := add_comm _ _
          _ ≤ ψ + (1 : ℝ)/2 := add_le_add_left qψ.le _
          _ = _ := add_comm _ _
        exact (ENNReal.ofReal_le_ofReal advantage).trans (pointwiseSuccess (T+1) word i)
      obtain ⟨word,dummy,measurable,paid⟩ :=
        trailing_original_paper_standard_ordinary_actual_expected_lower
          more M encode distinct blank T num den numPos denPos enough huge pTwo initialState
          physicalBlank controlCode symbolCode readControl readSymbol controlInverse symbolInverse
          rationalSuccess
      refine ⟨word,?_,measurable,?_⟩
      · intro i last
        have lastVal : i.val = T :=
          Nat.add_right_cancel (show i.val + 1 = T + 1 from last)
        have lastIndex : i = ⟨T,Nat.lt_succ_self T⟩ := Fin.ext lastVal
        rw [lastIndex]
        exact dummy
      · exact original_paper_real_log_lower_of_rational_expected T A time Apos _ paid

end TwoTapes.TrailingInput
