module
public import SharpSparseBases.AlgorithmMachineTwoDirectRoundHostCore

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRoundHost
open Turing StackLinker CountedStackCompiler
open TwoSampleRowSource TwoDirectFeedback
local instance fEq2:DecidableEq F:=TwoDirectRoundHost.fEq
local instance cEq2:DecidableEq C:=TwoDirectRoundHost.cEq
local instance lEq2:DecidableEq L:=TwoDirectRoundHost.lEq
local instance bankEq2:DecidableEq Bank:=TwoDirectRoundHost.bankEq
variable {N r:ℕ}
def static (T:TwoTable N r N) (S:Finset (Fin r)):TrialEvaluate.Field→List Bool:=
  TrialEvaluate.staticWords (2*width N r+1) 1 ((order N).map (fun _=>1))
    (Recount.sourceRequests (order N) (PivotAttemptCycle.directIncidence T)) (Bitmap.mask S)
def feedbackWords (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r)) (cur:TwoBox N N) (queue:List Bool):F→List Bool:=
  DynamicLoop.owners side (DynamicRound.base (Recount.sourceRow (order N) cur) [] queue (static T S)) []
def trialQueue (T:TwoTable N r N) (x:Fin N) (S:Finset (Fin r)):List Bool:=
  TrialList.queueWire (TrialList.sourceBoxes (order N) (ts T x S))
def genWords (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ) (after:Bool):C→List Bool:=
  if after then (TwoResidualCandidates.output T S x w).stk else (TwoResidualCandidates.input T S x w).stk
def ledgerWords (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (cur old:TwoBox N N) (valid after:Bool):L→List Bool:=
  let row:=Bitmap.mask (directFinish T x S).rows
  let col:=Bitmap.mask (directFinish T x S).last
  let c:=Recount.sourceRow (order N) cur
  let b:=Recount.sourceRow (order N) old
  if after then (TwoCompletionLedger.output true valid c row col b).stk
  else (TwoCompletionLedger.input true valid c row col b).stk
def input (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ) (cur old:TwoBox N N) (valid:Bool):Cfg:=
  cfg (some (.gen side (.residual (.copy .rows .take)))) side
    (feedbackWords side T S cur [false]) (genWords T S x w false) (ledgerWords T S x cur old valid false)
def afterGen (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ) (cur old:TwoBox N N) (valid:Bool):Cfg:=
  cfg (some (.ledger side (.now (.copy 0 .take)))) side
    (feedbackWords side T S cur (trialQueue T x S)) (genWords T S x w true) (ledgerWords T S x cur old valid false)
def afterLedger (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ) (cur old:TwoBox N N) (valid:Bool):Cfg:=
  cfg (some (.feedback side (.seed side))) side
    (feedbackWords side T S cur (trialQueue T x S)) (genWords T S x w true) (ledgerWords T S x cur old valid true)
def output (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ) (cur old:TwoBox N N) (valid:Bool) (best:TwoTrial N r N):Cfg:=
  cfg none (!side)
    (feedbackWords (!side) T (S\best.marks) (unionGridBox cur best.box) []) (genWords T S x w true) (ledgerWords T S x cur old valid true)
theorem current_exact (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r)) (cur:TwoBox N N) (queue:List Bool):
    feedbackWords side T S cur queue (currentKey side)=Recount.sourceRow (order N) cur:=by
  cases side <;> rfl
theorem residual_exact (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r)) (cur:TwoBox N N) (queue:List Bool):
    feedbackWords side T S cur queue (residualKey side)=Bitmap.mask S:=by
  cases side <;> rfl
theorem queue_exact (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r)) (cur:TwoBox N N) (queue:List Bool):
    feedbackWords side T S cur queue queueKey=queue:=by cases side <;> rfl
theorem gen_residual (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ) (after:Bool):
    genWords T S x w after (.inl TwoResidualPrepare.residual)=Bitmap.mask S:=by cases after <;> rfl
theorem gen_queue (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ) (after:Bool):
    genWords T S x w after (.inr TwoResidualCandidates.queueOwner)=(if after then trialQueue T x S else [false]):=by
  cases after
  · rfl
  · exact TwoResidualCandidates.queue_exact T S x w
theorem gen_projection (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ) (cur old:TwoBox N N) (valid after:Bool):
    let f:=feedbackWords side T S cur (if after then trialQueue T x S else [false])
    let c:=genWords T S x w after
    project (genLayout side) (owners side f c (ledgerWords T S x cur old valid false))=c:=by
  intro f c
  funext j
  change (owners _ _ _ _ (genSlot side j)).map id=_
  rw [List.map_id]
  cases h:genRoute side j with
  | none=>simp [genSlot,h,owners]
  | some k=>
    rcases gen_cases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [show genSlot side (.inl TwoResidualPrepare.residual)=.inl (residualKey side) from rfl]
      exact (residual_exact side T S cur _).trans (gen_residual T S x w after).symm
    · rw [show genSlot side (.inr TwoResidualCandidates.queueOwner)=.inl queueKey from rfl]
      exact (queue_exact side T S cur _).trans (gen_queue T S x w after).symm
theorem ledger_projection (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ) (cur old:TwoBox N N) (valid after:Bool):
    let f:=feedbackWords side T S cur (trialQueue T x S)
    let c:=genWords T S x w true
    let l:=ledgerWords T S x cur old valid after
    project (ledgerLayout side) (owners side f c l)=l:=by
  intro f c l
  funext j
  change (owners _ _ _ _ (ledgerSlot side j)).map id=_
  rw [List.map_id]
  cases h:ledgerRoute side j with
  | none=>simp [ledgerSlot,h,owners]
  | some k=>
    rcases ledger_cases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · change feedbackWords side T S cur (trialQueue T x S) (currentKey side)=_
      rw [current_exact];cases after <;> rfl
    · change (TwoResidualCandidates.output T S x w).stk (.inr TwoResidualCandidates.rowOwner)=_
      rw [TwoResidualCandidates.row_exact];cases after <;> rfl
    · change (TwoResidualCandidates.output T S x w).stk (.inr TwoResidualCandidates.finishOwner)=_
      rw [TwoResidualCandidates.finish_exact];cases after <;> rfl
end SharpSparseBases.Algorithm.Binary.TwoDirectRoundHost
