module
public import SharpSparseBases.AlgorithmMachineTwoDirectRoundHostBounds

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
open CountedStackCompiler TwoSampleRowSource TwoDirectFeedback
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option maxHeartbeats 5000000
namespace TwoDirectSamplePivot
variable {N r:ℕ}
def inputMax (X w:ℕ):ℕ:=TwoDirectSampleFixed.inputMax X+DirectPivotHost.inputP X w
theorem input_bound (X w:ℕ) (T:TwoTable N r N) (x:Fin N) (hN:N≤X) (hr:r≤X):
    Bounded (input T x w).stk (inputMax X w):=by
  have ha:=TwoDirectSampleFixed.input_bound X T x hN hr
  have hb:=DirectPivotHost.input_bound (TwoFixedRow.table T) N N r w
  have htab:=DirectRequestLoop.table_bound T X hN hr hN
  have hb':DirectPivotHost.inputBound N N r w (TwoFixedRow.table T).length≤DirectPivotHost.inputP X w:=by
    unfold DirectPivotHost.inputP DirectPivotHost.inputBound
    change (TwoFixedRow.table T).length≤DirectRequestLoop.tableSize X at htab
    omega
  intro j;cases j with
  | inl j=>exact (ha j).trans (by unfold inputMax;omega)
  | inr j=>
    cases h:route j with
    | some k=>simp [input,cfg,owners,h]
    | none=>
      simp only [input,cfg,owners,h,Option.isSome_none,Bool.false_eq_true,ite_false]
      exact ((hb j).trans hb').trans (by unfold inputMax;omega)
end TwoDirectSamplePivot
namespace TwoDirectAllQueue
variable {N r:ℕ}
def inputMax (X w:ℕ):ℕ:=TwoDirectSamplePivot.inputMax X w+1
theorem input_bound (X w:ℕ) (T:TwoTable N r N) (x:Fin N) (hN:N≤X) (hr:r≤X):
    Bounded (input T x w).stk (inputMax X w):=by
  have ha:=TwoDirectSamplePivot.input_bound X w T x hN hr
  intro j;cases j with
  | inl j=>exact (ha j).trans (by unfold inputMax;omega)
  | inr j=>
    cases j with
    | rev j=>cases j <;> simp [input,cfg,owners,route,beforeQueue,TwoDirectQueue.owners,ReverseFieldQueue.owners,inputMax]
    | _=>simp [input,cfg,owners,route,beforeQueue,TwoDirectQueue.owners,inputMax]
end TwoDirectAllQueue
namespace TwoResidualCandidates
local instance aEq2:DecidableEq A:=TwoResidualCandidates.aEq
local instance bEq2:DecidableEq B:=TwoResidualCandidates.bEq
local instance bankEq2:DecidableEq Bank:=TwoResidualCandidates.bankEq
variable {N r:ℕ}
def inputMax (X w:ℕ):ℕ:=TwoResidualPrepare.inputP X X+TwoDirectAllQueue.inputMax X w
theorem input_bound (X w:ℕ) (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (hN:N≤X) (hr:r≤X):
    Bounded (input T S x w).stk (inputMax X w):=by
  have hlen:(original T).length=N*r*N:=TwoDenseRankPreserve.dense_length T
  have ha:=TwoResidualPrepare.input_bound N r (original T) (Bitmap.mask S) hlen (Bitmap.mask_length S)
  have ha':TwoResidualPrepare.inputP N r≤TwoResidualPrepare.inputP X X:=by unfold TwoResidualPrepare.inputP;gcongr
  have hs:S.card≤r:=by simpa using Finset.card_le_univ S
  have hb:=TwoDirectAllQueue.input_bound X w (relabelTwo T S) x hN (hs.trans hr)
  intro j;cases j with
  | inl j=>exact ((ha j).trans ha').trans (by unfold inputMax;omega)
  | inr j=>
    cases h:route j with
    | some k=>simp [input,cfg,owners,h]
    | none=>
      simp only [input,cfg,owners,h,Option.isSome_none,Bool.false_eq_true,ite_false]
      exact (hb j).trans (by unfold inputMax;omega)
end TwoResidualCandidates
namespace TwoDirectRoundHost
variable {N r:ℕ}
local instance fEq5:DecidableEq F:=TwoDirectRoundHost.fEq
local instance cEq5:DecidableEq C:=TwoDirectRoundHost.cEq
local instance lEq5:DecidableEq L:=TwoDirectRoundHost.lEq
local instance bankEq5:DecidableEq Bank:=TwoDirectRoundHost.bankEq
def feedbackInputMax (X:ℕ):ℕ:=
  let u:=width X X
  DynamicRound.inputSize (2*u+1) (2*X) X (DirectRequestLoop.requestSize X)
    ((2*X)*(2*(2*u+1)+1)) 0 (2*X)
theorem feedback_input_bound (side:Bool) (X:ℕ) (T:TwoTable N r N) (S:Finset (Fin r)) (cur:TwoBox N N)
    (hN:N≤X) (hr:r≤X):Bounded (feedbackWords side T S cur [false]) (feedbackInputMax X):=by
  let u:=width N r
  let weights:=(order N).map (fun _=>1)
  let req:=Recount.sourceRequests (order N) (PivotAttemptCycle.directIncidence T)
  have h:=RoundFeedbackKernel.input_bound side (2*u+1) 1 [] (Recount.sourceRow (order N) cur)
    (Bitmap.mask S) weights req (by simp)
  have hw:weights.length=2*N:=by simp [weights,order_length]
  have hc:(Recount.sourceRow (order N) cur).length=2*N:=by simp [Recount.sourceRow,order_length]
  simp only [hw,Bitmap.mask_length,List.length_nil,hc] at h
  have hreq:(Recount.recountWire req).length≤DirectRequestLoop.requestSize X:=DirectRequestLoop.request_bound T X hN hr hN
  have hwidth:u≤width X X:=by unfold u width;omega
  have hraw:(WeightScan.rawWeights (2*u+1) weights).length≤(2*X)*(2*(2*width X X+1)+1):=by
    rw [WeightScan.rawWeights_length,hw]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hmax:DynamicRound.inputSize (2*u+1) (2*N) r (Recount.recountWire req).length
      (WeightScan.rawWeights (2*u+1) weights).length 0 (2*N)≤feedbackInputMax X:=by
    unfold feedbackInputMax DynamicRound.inputSize TrialList.size
    dsimp only
    gcongr
  exact fun j=>(h j).trans hmax
def inputMax (X w:ℕ):ℕ:=feedbackInputMax X+TwoResidualCandidates.inputMax X w+2*X+1
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
theorem ledger_input_bound (X:ℕ) (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (cur old:TwoBox N N)
    (valid:Bool) (hN:N≤X):Bounded (ledgerWords T S x cur old valid false) (2*X+1):=by
  intro j
  cases j with
  | now j=>cases j with
    | union j=>cases j <;> simp [ledgerWords,TwoCompletionLedger.input,TwoCompletionLedger.cfg,TwoCompletionLedger.owners,TwoCompletionNow.owners,Bitmap.owners]
    | _=>simp [ledgerWords,TwoCompletionLedger.input,TwoCompletionLedger.cfg,TwoCompletionLedger.owners,TwoCompletionNow.owners,Recount.sourceRow,order_length,Bitmap.mask_length] <;> omega
  | cmp j=>cases j with
    | mask b=>cases b <;> simp [ledgerWords,TwoCompletionLedger.input,TwoCompletionLedger.cfg,TwoCompletionLedger.owners,TwoCompletionCompare.owners,Recount.sourceRow,order_length] <;> omega
    | count b=>cases b <;> simp [ledgerWords,TwoCompletionLedger.input,TwoCompletionLedger.cfg,TwoCompletionLedger.owners,TwoCompletionCompare.owners]
    | _=>simp [ledgerWords,TwoCompletionLedger.input,TwoCompletionLedger.cfg,TwoCompletionLedger.owners,TwoCompletionCompare.owners]
  | _=>simp [ledgerWords,TwoCompletionLedger.input,TwoCompletionLedger.cfg,TwoCompletionLedger.owners]
theorem input_bound (side:Bool) (X w:ℕ) (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (cur old:TwoBox N N) (valid:Bool)
    (hN:N≤X) (hr:r≤X):Bounded (input side T S x w cur old valid).stk (inputMax X w):=by
  have hf:=feedback_input_bound side X T S cur hN hr
  have hc:=TwoResidualCandidates.input_bound X w T S x hN hr
  have hl:=ledger_input_bound X T S x cur old valid hN
  intro j;cases j with
  | inl j=>exact (hf j).trans (by unfold inputMax;omega)
  | inr j=>cases j with
    | inl j=>cases h:genRoute side j with
      | some k=>simp [input,cfg,owners,h]
      | none=>
        simp only [input,cfg,owners,h,Option.isSome_none,Bool.false_eq_true,ite_false]
        exact (hc j).trans (by unfold inputMax;omega)
    | inr j=>cases h:ledgerRoute side j with
      | some k=>simp [input,cfg,owners,h]
      | none=>
        simp only [input,cfg,owners,h,Option.isSome_none,Bool.false_eq_true,ite_false]
        exact (hl j).trans (by unfold inputMax;omega)
end TwoDirectRoundHost
end SharpSparseBases.Algorithm.Binary
