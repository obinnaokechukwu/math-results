module
public import SharpSparseBases.AlgorithmMachineTwoDirectRoundHostStages
public import SharpSparseBases.AlgorithmMachineRoundFeedbackTape

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRoundHost
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource TwoDirectFeedback
local instance fEq4:DecidableEq F:=TwoDirectRoundHost.fEq
local instance cEq4:DecidableEq C:=TwoDirectRoundHost.cEq
local instance lEq4:DecidableEq L:=TwoDirectRoundHost.lEq
local instance bankEq4:DecidableEq Bank:=TwoDirectRoundHost.bankEq
variable {N r:ℕ}
def feedbackPrice (T:TwoTable N r N) (x:Fin N) (S:Finset (Fin r)):ℕ:=
  let u:=width N r
  let K:=(order N).length
  let weights:=(order N).map (fun _=>1)
  let requests:=Recount.sourceRequests (order N) (PivotAttemptCycle.directIncidence T)
  RoundFeedbackKernel.priceBound u (2*K+2*r+2) K r (Recount.recountWire requests).length
    (WeightScan.rawWeights (2*u+1) weights).length (ts T x S).length
theorem feedback_actual (side:Bool) (T:TwoTable N r N) (x:Fin N) (S:Finset (Fin r)) (hS:S.Nonempty) (cur:TwoBox N N):
    ∃ best,bestTrial S (ts T x S)=some best ∧
      ∃ n≤feedbackPrice T x S,
        Ticks (TM2.step RoundFeedbackKernel.machine) n
          (RoundFeedbackKernel.cfg (some (.seed side)) none (feedbackWords side T S cur (trialQueue T x S)))
          (RoundFeedbackKernel.cfg none none (feedbackWords (!side) T (S\best.marks) (unionGridBox cur best.box) [])):=by
  obtain ⟨best,hbest,n,hn,h⟩:=source_round side T x S hS cur
  let u:=width N r
  let K:=(order N).length
  let weights:=(order N).map (fun _=>1)
  let requests:=Recount.sourceRequests (order N) (PivotAttemptCycle.directIncidence T)
  let records:=(ClearedRound.sourceRecords (order N) (fun _=>1) 1 S (ts T x S)).length-1
  let boxes:=TrialList.sourceBoxes (order N) (ts T x S)
  have hk:(Recount.sourceRow (order N) cur).length=K:=by simp [Recount.sourceRow,K]
  have hkw:weights.length=K:=by simp [weights,K]
  have hres:(Bitmap.mask S).length=r:=Bitmap.mask_length S
  have hreq:requests.length=r:=by simp [requests,Recount.sourceRequests]
  have hB:boxes.length=(ts T x S).length:=by simp [boxes,TrialList.sourceBoxes]
  have hT:records≤boxes.length:=by
    unfold records ClearedRound.sourceRecords
    simp only [List.length_map,hB]
    exact (Nat.sub_le _ _).trans (List.length_filter_le ..)
  have hh:=RoundFeedbackKernel.clock_bound u (2*K+2*r+2) 1 (Recount.sourceRow (order N) cur) (Bitmap.mask S)
    weights requests boxes.length records (hk.trans hkw.symm) (hreq.trans hres.symm) hT
  rw [hk,hres,hkw,hB] at hh
  rw [hB] at hn
  have h':n≤feedbackPrice T x S:=hn.trans hh
  exact ⟨best,hbest,n,h',h⟩
def price (X w:ℕ) (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N):ℕ:=
  TwoResidualPrepare.price N r+TwoDirectAllQueue.price X X w (relabelTwo T S) x+1+
  TwoCompletionLedger.price (2*N) N N (2*N)+feedbackPrice T x S+1
theorem actual (X J w:ℕ) (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (cur old:TwoBox N N) (valid:Bool)
    (hw:AxisCompactWidth.pivotWidth 0 J X≤w) (hwpos:0<w) (hP:X<2^w)
    (hNX:N≤X) (hrX:r≤X) (hN:0<N) (hS:S.Nonempty):
    ∃ best,bestTrial S (ts T x S)=some best ∧
      ∃ n≤price X w T S x,Ticks (TM2.step machine) n (input side T S x w cur old valid)
        (output side T S x w cur old valid best):=by
  obtain ⟨n,hn,hgen⟩:=TwoResidualCandidates.actual X X J w T S x hw hwpos hP hNX hrX hNX hrX hN hS
  obtain ⟨m,hm,hledger⟩:=ledger_stage side T S x w cur old valid
  obtain ⟨best,hbest,q,hq,hfeedback⟩:=feedback_actual side T x S hS cur
  refine ⟨best,hbest,n+m+(q+1),?_,?_⟩
  · unfold price;omega
  · exact ticks_join (ticks_join (gen_stage side T S x w n cur old valid hgen) hledger)
      (feedback_stage side T S x w q cur old valid best hfeedback)
def nextBest (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (cur old:TwoBox N N) (valid:Bool):TwoBox N N:=
  let now:=unionGridBox cur (directFinish T x S)
  if valid then TwoCompletionCompare.minBox old now else now
theorem output_best (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ)
      (cur old:TwoBox N N) (valid:Bool) (best:TwoTrial N r N):
    (output side T S x w cur old valid best).stk (.inr (.inr TwoCompletionLedger.best))=
      Recount.sourceRow (order N) (nextBest T S x cur old valid):=by
  change TwoCompletionCompare.choose valid (Recount.sourceRow (order N) old)
    (List.zipWith (Bitmap.bitOp .union) (Recount.sourceRow (order N) cur)
      (Bitmap.mask (directFinish T x S).rows++Bitmap.mask (directFinish T x S).last))=_
  rw [←source_payload,Round.rowUnion]
  exact TwoCompletionCompare.choose_mask valid old (unionGridBox cur (directFinish T x S))
theorem output_valid (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ)
      (cur old:TwoBox N N) (valid:Bool) (best:TwoTrial N r N):
    (output side T S x w cur old valid best).stk (.inr (.inr TwoCompletionLedger.valid))=[true]:=rfl
end SharpSparseBases.Algorithm.Binary.TwoDirectRoundHost
