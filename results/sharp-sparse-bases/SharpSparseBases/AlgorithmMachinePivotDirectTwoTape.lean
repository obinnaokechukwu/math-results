module
public import SharpSparseBases.AlgorithmMachinePivotDirectTwoSource
public import SharpSparseBases.AlgorithmMachinePivotAllAttemptsTape
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotAttemptCycle
open SharpSparseBases.Algorithm WeightedGreedy SharpSparseBases
open PivotRawAttemptRoute PivotRawAttemptMachine
open Turing Turing.TM2to1 CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
variable {R r N:ℕ}
set_option maxHeartbeats 3000000 in
theorem encoded_direct_compact_one_tape (T:TwoTable R r N) (incidence:Fin r→List (GridCell (Fin R) (Fin N) TwoZ))
 (hinc:∀c q,q∈incidence c↔q∈solvedGrid T c)
 (S P w Q:ℕ) (hw:AxisCompactWidth.pivotWidth 0 S P≤w) (hwpos:0<w) (hP:P<2^w)
 (hR:R≤P) (hr:r≤P) (hN:N≤P) (hRpos:0<R) (hNpos:0<N)
 (hQ:(Recount.recountWire (Recount.sourceRequests (GreedyBox.canonicalOrder (R:=R) (N:=N) twoOrder) incidence)).length≤Q):
 let labels:=GreedyBox.canonicalOrder (R:=R) (N:=N) twoOrder
 let rad:=forwardRad R N twoB
 let req:=Recount.sourceRequests labels incidence
 let res:=Bitmap.mask (Finset.univ:Finset (Fin r))
 let weights:=WeightScan.rawWeights w (labels.map (PivotBaseDot.axisWeight 1 (fun i:Fin 0=>Fin.elim0 i) 1))
 let expected:=TrialList.queueWire ((directPivotTrials T).reverse.map (fun t=>Recount.sourceRow labels t.box))
 ∃z:TapeCfg (@Alphabet 0) (Control 0) Register,∃n≤SingletonTape.ordinaryClock (inputP 0 P w Q) (compactClock 0 P w Q) 4,
 TrCfg (cfg none none (state (staticWords rad r w 1 weights (Recount.recountWire req) res expected) [false])) z ∧
 Ticks (TM1.step (tr machine)) n (packedTape (inputP 0 P w Q)
  (input (staticWords rad r w 1 weights (Recount.recountWire req) res [false]) (paramWire twoEquiv (directJobs R)))) z:=by
 intro labels rad req res weights expected
 obtain ⟨t,ht,hRun⟩:=encoded_direct_compact T incidence hinc S P w Q hw hwpos hP hR hr hN hRpos hNpos hQ
 let allJobs:=PivotParameterOrder.attempts R (Finset.univ:Finset (Fin r)).card twoOrder
 have hJobs:(directJobs R).length≤allJobs.length:=by simpa [allJobs] using directJobs_le R r
 have hValid:∀q∈directJobs R,q.1≤P∧q.2.2.2≤P:=by
   intro q hq;have H:=jobs_valid twoOrder 0 q hq
   exact ⟨by omega,by omega⟩
 have hparam:=param_length twoEquiv P (directJobs R) hR (fun i=>Fin.elim0 i) hValid
 obtain ⟨hj,hl,htail,hparamLimit,hL,hU⟩:=full_sizes twoEquiv (Finset.univ:Finset (Fin r)) incidence P w Q 1 1 (fun i=>Fin.elim0 i) hR hN hr (fun i=>Fin.elim0 i) hQ
 have hParam':(paramWire twoEquiv (directJobs R)).length≤paramsP 0 P:=hparam.trans (by unfold paramsP;gcongr;exact hJobs.trans hj)
 have hWeight:weights.length≤weightsP 0 P w:=by
   unfold weights weightsP;rw [weights_length,List.length_map];exact Nat.mul_le_mul_right _ hl
 have hRes:res.length=r:=Bitmap.mask_length _
 have hrad:∀i,rad i≤P:=rad_upper twoB P hR hN (fun j=>Fin.elim0 j)
 have hpos:∀i:Fin 2,0<rad i:=by
   intro i;fin_cases i
   · exact hRpos
   · exact hNpos
 have hWord:P+w+weights.length+(Recount.recountWire req).length+([false]:List Bool).length+1≤wordsP 0 P w Q:=by
   have hQ':(Recount.recountWire req).length≤Q:=hQ
   have hTail:1≤tailP 0 P:=by unfold tailP;omega
   change P+w+weights.length+(Recount.recountWire req).length+1+1≤P+w+P^(0+2)+labelsP 0 P+Q+weightsP 0 P w+tailP 0 P+1
   omega
 have hraw:=raw_width rad (fun _=>0) 0 0 r w 1 P (wordsP 0 P w Q) weights (Recount.recountWire req) res [false]
    hrad hpos (Nat.zero_le _) (Nat.zero_le _) hr hRes hWord
 have hStatic:∀j,(staticWords rad r w 1 weights (Recount.recountWire req) res [false] j).length≤wordsP 0 P w Q:=by
   intro j;cases j <;> simp only [staticWords,protectedWords] <;> first | exact Nat.zero_le _ | exact hraw _
 have hInput:Bounded (input (staticWords rad r w 1 weights (Recount.recountWire req) res [false]) (paramWire twoEquiv (directJobs R))).stk (inputP 0 P w Q):=by
   intro j
   cases j with
   | static j=>exact (hStatic j).trans (by unfold inputP;omega)
   | decode j=>cases j with
     | header j=>cases j with
       | stream=>exact hParam'.trans (by unfold inputP;omega)
       | _=>exact Nat.zero_le _
     | _=>exact Nat.zero_le _
   | _=>exact Nat.zero_le _
 exact ordinary_run _ _ (inputP 0 P w Q) t (compactClock 0 P w Q) hInput ht hRun
end SharpSparseBases.Algorithm.Binary.PivotAttemptCycle
