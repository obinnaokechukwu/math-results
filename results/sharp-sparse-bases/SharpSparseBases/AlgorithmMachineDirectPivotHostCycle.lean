module
public import SharpSparseBases.AlgorithmMachineDirectPivotHostRequests
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DirectPivotHost
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm PivotAttemptCycle
variable {R r N:ℕ}

def static (T:TwoTable R r N) (w:ℕ) (tail:List Bool):PivotRawAttemptMachine.RawBank 0→List Bool:=
 staticWords (rad R N) r w 1 (weightWord R N w) (sourceReq T)
 (Bitmap.mask (Finset.univ:Finset (Fin r))) tail
def expected (T:TwoTable R r N):List Bool:=
 TrialList.queueWire ((directPivotTrials T).reverse.map (fun t=>Recount.sourceRow (GreedyBox.canonicalOrder twoOrder) t.box))
theorem residual_full (r:ℕ):Bitmap.mask (Finset.univ:Finset (Fin r))=List.replicate r true:=by
 simp [Bitmap.mask,List.ofFn_const]

set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
theorem params_project (T:TwoTable R r N) (w:ℕ):
 ∀j,afterReq T w (paramsSlot j)=(PivotRawParams.input (rad R N) []).stk j:=by
 intro j;cases j with
 | radix i=>fin_cases i <;> simp [afterReq,ready,marked,afterWeights,afterOneRev,afterWeight,afterSeed,afterResidual,afterTarget,afterTokens,paramsSlot,cap,reverseDst,forwardDst,copySlot,raw,PivotTokenFields.owners,InitialMaskField.owners,dimensions,PivotRawParams.input,PivotRawParams.owners,rad,Function.update]
 | residual=>rfl
 | count j=>rfl
 | work=>rfl
 | loop j=>cases j with
   | emit k=>cases k <;> rfl
   | _=>rfl

set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
theorem static_project (T:TwoTable R r N) (w:ℕ):
 ∀j,afterReq T w (cycleSlot j)=PivotAttemptCycle.state (static T w [false]) [] j:=by
 intro j
 cases j with
 | static j=>
   cases j with
   | axis i=>fin_cases i <;> simp [afterReq,ready,marked,afterWeights,afterOneRev,afterWeight,afterSeed,afterResidual,afterTarget,afterTokens,cycleSlot,count,cap,reverseDst,forwardDst,copySlot,raw,PivotTokenFields.owners,InitialMaskField.owners,dimensions,static,staticWords,protectedWords,PivotRawAttemptRoute.rawWords,PivotAttemptCycle.state,rad,Function.update]
   | cap i=>fin_cases i <;> simp [afterReq,ready,marked,afterWeights,afterOneRev,afterWeight,afterSeed,afterResidual,afterTarget,afterTokens,cycleSlot,count,cap,reverseDst,forwardDst,copySlot,raw,PivotTokenFields.owners,InitialMaskField.owners,dimensions,static,staticWords,protectedWords,PivotRawAttemptRoute.rawWords,PivotAttemptCycle.state,rad,Function.update]
   | count=>simp [afterReq,ready,marked,afterWeights,afterOneRev,afterWeight,afterSeed,afterResidual,afterTarget,afterTokens,cycleSlot,count,cap,reverseDst,forwardDst,copySlot,raw,PivotTokenFields.owners,InitialMaskField.owners,dimensions,static,staticWords,protectedWords,PivotRawAttemptRoute.rawWords,PivotAttemptCycle.state,rad,Function.update]
   | residual=>change List.replicate r true=Bitmap.mask (Finset.univ:Finset (Fin r));rw [residual_full]
   | rank i=>rfl
   | _=>rfl
 | decode j=>cases j with
   | header k=>cases k <;> rfl
   | _=>rfl
 | attempt j=>rfl
 | copyWork=>rfl
 | moveWork=>rfl

theorem params_frame_cycle (j:PivotAttemptCycle.Bank 0)
 (h1:j≠PivotAttemptCycle.streamKey 0) (h2:∀i:Fin 2,j≠.static (.cap i)):
 ∀k,cycleSlot j≠paramsSlot k:=by
 have hp (k:PivotRawParams.Bank 0):cycleSlot j≠.params k:=by
   cases j with
   | static a=>cases a <;> intro h <;> cases h
   | _=>intro h;cases h
 intro k h
 cases k with
 | radix i=>exact h2 i (cycle_inj h)
 | loop l=>cases l with
   | emit a=>cases a with
     | out=>exact h1 (cycle_inj h)
     | _=>exact hp _ h
   | odo a=>exact hp _ h
 | residual=>exact hp _ h
 | count k=>exact hp _ h
 | work=>exact hp _ h

theorem cycle_project (T:TwoTable R r N) (w:ℕ) (u:Store)
 (hp:u stream=paramWire twoEquiv (directJobs R))
 (hc:∀i:Fin 2,u (cap i.castSucc)=List.replicate (rad R N i-1) false)
 (hf:∀j,(∀k,j≠paramsSlot k)→u j=afterReq T w j):
 ∀j,u (cycleSlot j)=PivotAttemptCycle.state (static T w [false]) (paramWire twoEquiv (directJobs R)) j:=by
 intro j
 by_cases h:j=PivotAttemptCycle.streamKey 0
 · subst j;exact hp
 by_cases h':∃i:Fin 2,j=.static (.cap i)
 · obtain ⟨i,rfl⟩:=h';exact hc i
 have h2:∀i:Fin 2,j≠.static (.cap i):=fun i hi=>h' ⟨i,hi⟩
 rw [hf _ (params_frame_cycle j h h2),static_project]
 cases j with
 | decode k=>cases k with
   | header a=>cases a <;> first | rfl | contradiction
   | _=>rfl
 | _=>rfl

theorem source_req_bound (T:TwoTable R r N) (P:ℕ) (hR:R≤P) (hr:r≤P) (hN:N≤P):
 (sourceReq T).length≤DirectRequestLoop.requestSize P:=DirectRequestLoop.request_bound T P hR hr hN

set_option maxHeartbeats 3000000 in
theorem cycleRun (T:TwoTable R r N) (S P w:ℕ) (hw:AxisCompactWidth.pivotWidth 0 S P≤w)
 (hwpos:0<w) (hP:P<2^w) (hR:R≤P) (hr:r≤P) (hN:N≤P) (hRpos:0<R) (hNpos:0<N)
 (s:Store)
 (ha:∀j,s (cycleSlot j)=PivotAttemptCycle.state (static T w [false]) (paramWire twoEquiv (directJobs R)) j):
 ∃n≤compactClock 0 P w (DirectRequestLoop.requestSize P),∃u,
 Ticks (TM2.step machine) n (cfg (some (.cycle .next)) none s) (cfg (some (.drain (FiniteDrain.start DrainCount))) none u) ∧
 u queue=expected T ∧ (∀j,(∀k,j≠cycleSlot k)→u j=s j):=by
 have hQ:=source_req_bound T P hR hr hN
 obtain ⟨n,hn,h⟩:=encoded_direct_compact T (directIncidence T) (incidence_exact T)
  S P w (DirectRequestLoop.requestSize P) hw hwpos hP hR hr hN hRpos hNpos hQ
 have e (tail:List Bool):static T w tail=staticWords (PivotRawAttemptMachine.forwardRad R N twoB) r w 1
  (WeightScan.rawWeights w ((GreedyBox.canonicalOrder (R:=R) (N:=N) twoOrder).map
      (PivotBaseDot.axisWeight 1 (fun i:Fin 0=>Fin.elim0 i) 1)))
  (sourceReq T) (Bitmap.mask (Finset.univ:Finset (Fin r))) tail:=by
   simp only [static,rad_raw,two_weights,weightWord]
 change Ticks _ n
   (PivotAttemptCycle.input
      (staticWords (PivotRawAttemptMachine.forwardRad R N twoB) r w 1
       (WeightScan.rawWeights w ((GreedyBox.canonicalOrder (R:=R) (N:=N) twoOrder).map
        (PivotBaseDot.axisWeight 1 (fun i:Fin 0=>Fin.elim0 i) 1))) (sourceReq T)
       (Bitmap.mask (Finset.univ:Finset (Fin r))) [false]) (paramWire twoEquiv (directJobs R)))
   (PivotAttemptCycle.cfg none none (PivotAttemptCycle.state
      (staticWords (PivotRawAttemptMachine.forwardRad R N twoB) r w 1
       (WeightScan.rawWeights w ((GreedyBox.canonicalOrder (R:=R) (N:=N) twoOrder).map
        (PivotBaseDot.axisWeight 1 (fun i:Fin 0=>Fin.elim0 i) 1))) (sourceReq T)
       (Bitmap.mask (Finset.univ:Finset (Fin r))) (expected T)) [false])) at h
 rw [←e [false],←e (expected T)] at h
 obtain ⟨u,hu,p,f⟩:=childRun cycleLayout Phase.cycle (fun _=>.drain (FiniteDrain.start DrainCount)) PivotAttemptCycle.machine
   (fun _=>rfl) h (fun _=>rfl) ha
 exact ⟨n,hn,u,hu,p (.static .tail),f⟩
end SharpSparseBases.Algorithm.Binary.DirectPivotHost
