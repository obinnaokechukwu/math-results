module

public import TrailingOriginalFiniteAlphabetBitVecRetraction
public import TrailingOriginalPaperPointwiseRealLogEventualExpectedTime
public import TrailingOriginalPaperWideRealLogEventualExpectedTime
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace TwoTapes.TrailingInput

open scoped ENNReal
open MeasureTheory TwoTapes.StagedDecoder TwoTapes.BalancedRateWindows
open TwoTapes.ReplyCutResource TwoTapes.AdaptiveCube

/-- The actual held-control alphabet consists of the original state and
one optional finite parallel action, not the elapsed clock or a run. -/
theorem original_ordinary_held_control_finite (arity : Nat) (Q Γ : Type)
    [Finite Q] [Finite Γ] :
    Finite (OriginalPaperOrdinaryHeldControl arity Q Γ) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let _ : Fintype TwoTapes.StagedDecoder.Motion :=
    Fintype.ofList [.left,.stay,.right] (by
      intro m
      cases m <;> simp)
  exact Finite.of_fintype (OriginalPaperOrdinaryHeldControl arity Q Γ)

theorem trailing_original_paper_pointwise_eventual_real_log_expected_lower_of_finite
    {p arity : Nat} {Q Sym Γ : Type} [Finite Q] [Finite Sym] [Finite Γ]
    [DecidableEq Γ]
    (more : p < arity) (pTwo : 2 ≤ p)
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ)
    (encode : Bool → Γ) (distinct : encode false ≠ encode true) (blank : Γ)
    (initialState : Q) (physicalBlank : Sym)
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
  let _ : Finite (OriginalPaperOrdinaryHeldControl arity Q Γ) :=
    original_ordinary_held_control_finite arity Q Γ
  obtain ⟨c,controlCode,readControl,controlInverse⟩ :=
    original_finite_alphabet_has_bitvec_retraction (OriginalPaperOrdinaryHeldControl arity Q Γ)
  obtain ⟨β,symbolCode,readSymbol,symbolInverse⟩ :=
    original_finite_alphabet_has_bitvec_retraction Sym
  exact trailing_original_paper_pointwise_eventual_real_log_expected_lower
    (c := c) (β := β) more pTwo M encode distinct blank initialState physicalBlank
    controlCode symbolCode readControl readSymbol controlInverse symbolInverse
    ψ positive pointwiseSuccess

theorem trailing_original_paper_wide_eventual_real_log_expected_lower_of_finite
    {p arity : Nat} {Q Sym Γ : Type} [Finite Q] [Finite Sym] [Finite Γ]
    [DecidableEq Γ]
    (more : p < arity) (pTwo : 2 ≤ p)
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ)
    (encode : Bool → Γ) (distinct : encode false ≠ encode true) (blank : Γ)
    (initialState : Q) (physicalBlank : Sym)
    (ψ : ℝ) (positive : 0 < ψ)
    (wholeSuccess : ∀ (U : Nat) (word : Fin U → OriginalPaperParallelAction arity Γ),
      ENNReal.ofReal ψ ≤
        originalOrdinaryStandardFair {x | originalOrdinaryWholePreReports M blank word
          (originalPaperOrdinaryBlank (p := p) initialState physicalBlank) x}) :
    ∃ A U0 : Nat, 0 < A ∧ ∀ U : Nat, U0 ≤ U →
      ∃ word : Fin U → OriginalPaperParallelAction arity Γ,
        (∀ i : Fin U, i.val + 1 = U → word i = (fun _ => (blank,.stay))) ∧
        let elapsed := originalOrdinaryExtendedActionWork M
          (originalPaperScheduleOfFiniteActionWord word)
          (originalPaperOrdinaryBlank (p := p) initialState physicalBlank) U 0
        Measurable elapsed ∧
          ENNReal.ofReal (originalPaperRealRoundRate (U : ℝ) / (8*(A : ℝ))) ≤
            MeasureTheory.lintegral originalOrdinaryStandardFair elapsed := by
  let _ : Finite (OriginalPaperOrdinaryHeldControl arity Q Γ) :=
    original_ordinary_held_control_finite arity Q Γ
  obtain ⟨c,controlCode,readControl,controlInverse⟩ :=
    original_finite_alphabet_has_bitvec_retraction (OriginalPaperOrdinaryHeldControl arity Q Γ)
  obtain ⟨β,symbolCode,readSymbol,symbolInverse⟩ :=
    original_finite_alphabet_has_bitvec_retraction Sym
  exact trailing_original_paper_wide_eventual_real_log_expected_lower
    (c := c) (β := β) more pTwo M encode distinct blank initialState physicalBlank
    controlCode symbolCode readControl readSymbol controlInverse symbolInverse
    ψ positive wholeSuccess

end TwoTapes.TrailingInput
