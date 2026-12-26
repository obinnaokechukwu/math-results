module
public import SharpSparseBases.AlgorithmMachineTwoDirectRoundRefreshData
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRoundRefresh
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
open TwoDirectRoundHost TwoSampleRowSource TwoDirectFeedback
open SharpSparseBases.Algorithm
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
noncomputable section
variable {N r:ℕ}
theorem kept_exact (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r))
    (x:Fin N) (w:ℕ) (cur old:TwoBox N N) (valid:Bool) (best:TwoTrial N r N)
 (j:Bank) (h:keep j=true):
    (TwoDirectRoundHost.output side T S x w cur old valid best).stk j=
      (TwoDirectRoundHost.input (!side) T (S\best.marks) x w (unionGridBox cur best.box) (nextBest T S x cur old valid) true).stk j:=by
  cases j with
  | inl j=>
    have hq:j≠queueKey:=by simpa [keep] using h
    change feedbackWords (!side) T (S\best.marks) (unionGridBox cur best.box) [] j=
      feedbackWords (!side) T (S\best.marks) (unionGridBox cur best.box) [false] j
    -- queue only, all feedback banks restored
    cases j with
    | inner j=>
      have hk:DynamicLoop.swap (!side) j≠.list .queue:=by
        intro e
        have e':=congrArg (DynamicLoop.swap (!side)) e
        rw [DynamicLoop.swap_inv] at e'
        have hs:DynamicLoop.swap (!side) (.list .queue)=.list .queue:=by cases side <;> rfl
        rw [hs] at e'
        exact hq (congrArg DynamicLoop.Bank.inner e')
      simp only [feedbackWords,DynamicLoop.owners]
      generalize DynamicLoop.swap (!side) j=k at hk ⊢
      cases k with
      | list k=>cases k with
        | queue=>exact (hk rfl).elim
        | child k=>simp only [DynamicRound.base,TrialList.owners]
        | _=>rfl
      | _=>rfl
    | _=>rfl
  | inr j=>cases j with
    | inl j=>cases j with
      | inl j=>cases j with
        | originalM=>
          change (TwoResidualCandidates.output T S x w).stk (.inl .originalM)=_
          rw [TwoResidualCandidates.original_exact];rfl
        | dim=>
          change (TwoResidualCandidates.output T S x w).stk (.inl .dim)=_
          rw [TwoResidualCandidates.dim_exact];rfl
        | _=>simp [keep] at h
      | inr j=>simp [keep] at h
    | inr j=>
      have hj:j=TwoCompletionLedger.best ∨ j=TwoCompletionLedger.valid:=by simpa [keep] using h
      rcases hj with rfl|rfl
      · rw [output_best];rfl
      · rw [output_valid];rfl
end
end SharpSparseBases.Algorithm.Binary.TwoDirectRoundRefresh
