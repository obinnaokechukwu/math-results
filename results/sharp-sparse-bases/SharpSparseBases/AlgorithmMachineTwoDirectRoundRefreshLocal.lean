module
public import SharpSparseBases.AlgorithmMachineTwoDirectRoundRefreshData
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRoundRefresh
open TwoDirectRoundHost TwoSampleRowSource TwoDirectFeedback
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option synthInstance.maxSize 100000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
variable {N r:ℕ}
theorem residual_scratch_empty (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ)
    (cur old:TwoBox N N) (valid:Bool) (j:TwoResidualPrepare.Bank)
    (h:keep (.inr (.inl (.inl j)))=false):
    (TwoDirectRoundHost.input side T S x w cur old valid).stk (.inr (.inl (.inl j)))=[]:=by
  simp only [TwoDirectRoundHost.input,TwoDirectRoundHost.cfg,TwoDirectRoundHost.owners,genWords,
    TwoResidualCandidates.input,TwoResidualCandidates.cfg,TwoResidualCandidates.owners,
    TwoResidualPrepare.input,TwoResidualPrepare.cfg,TwoResidualPrepare.owners]
  cases j with
  | originalM=>simp [keep] at h
  | dim=>simp [keep] at h
  | matrix j=>cases j with
    | child j=>cases j with
      | child j=>cases j <;> rfl
      | _=>rfl
    | _=>rfl
  | count j=>cases j <;> rfl
  | _=>rfl
theorem ledger_scratch_empty (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ)
    (cur old:TwoBox N N) (valid:Bool) (j:TwoCompletionLedger.Bank)
    (h:keep (.inr (.inr j))=false):
    (TwoDirectRoundHost.input side T S x w cur old valid).stk (.inr (.inr j))=[]:=by
  simp only [TwoDirectRoundHost.input,TwoDirectRoundHost.cfg,TwoDirectRoundHost.owners,ledgerWords,
    TwoCompletionLedger.input,TwoCompletionLedger.cfg,TwoCompletionLedger.owners]
  cases j with
  | now j=>cases j with
    | union j=>cases j <;> rfl
    | _=>rfl
  | cmp j=>cases j with
    | mask b=>
      cases b with
      | false=>exfalso;exact Bool.noConfusion (show true=false from h)
      | true=>rfl
    | valid=>simp [keep,TwoCompletionLedger.valid] at h
    | count b=>cases b <;> rfl
    | _=>rfl
  | rev=>rfl
end SharpSparseBases.Algorithm.Binary.TwoDirectRoundRefresh
