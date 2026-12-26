module
public import SharpSparseBases.AlgorithmMachinePivotDirectTwoCore
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotAttemptCycle
open SharpSparseBases.Algorithm WeightedGreedy SharpSparseBases
open Turing ConditionalTM2
open PivotRawAttemptMachine PivotRawAttemptRoute
variable {R r N:ℕ}
set_option maxHeartbeats 4000000 in
theorem encoded_direct_compact (T:TwoTable R r N) (incidence:Fin r→List (GridCell (Fin R) (Fin N) TwoZ))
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
 ∃t≤compactClock 0 P w Q,Ticks (TM2.step machine) t
 (input (staticWords rad r w 1 weights (Recount.recountWire req) res [false]) (paramWire twoEquiv (directJobs R)))
 (cfg none none (state (staticWords rad r w 1 weights (Recount.recountWire req) res expected) [false])):=by
 intro labels rad req res weights expected
 let jobs:=directJobs R
 let allJobs:=PivotParameterOrder.attempts R (Finset.univ:Finset (Fin r)).card twoOrder
 let tailLimit:=1+allJobs.length*stepSize labels.length
 let paramLimit:=allJobs.length*recordBudget 0 P+1
 let L:=wordLimit P w (LocalGridMembership.dims 0 R N twoB).prod labels.length (Recount.recountWire req).length weights.length tailLimit
 let U:=L+paramLimit
 let M:=rawBudget (fun i:Fin 2=>rad i.rev) R N r P w L req res
 let cost:=cycleBudget 0 P L U tailLimit M
 have hJobs:jobs.length≤allJobs.length:=by simpa [jobs,allJobs] using directJobs_le R r
 have hValid:∀q∈jobs,q.1≤P∧0<q.2.2.2∧q.2.2.2≤R-1:=by
   intro q hq
   have H:=jobs_valid twoOrder 0 q hq
   exact ⟨by omega,H.2.1,H.2.2⟩
 have hParam:(paramWire twoEquiv jobs).length≤paramLimit:=by
   have H:=param_length twoEquiv P jobs hR (fun i=>Fin.elim0 i)
     (fun q hq=>⟨(hValid q hq).1,by have :=(hValid q hq).2.2;omega⟩)
   exact H.trans (by unfold paramLimit;gcongr)
 have hTail:([false]:List Bool).length+jobs.length*stepSize labels.length≤tailLimit:=by
   unfold tailLimit;simp only [List.length_singleton];gcongr
 obtain ⟨t,ht,hRun⟩:=encoded_jobs twoB twoEquiv (solvedGrid T) incidence hinc Finset.univ jobs
   S P 1 1 w tailLimit paramLimit (fun i=>Fin.elim0 i) [false]
   hw hwpos hP (by decide) hR hr hN hNpos (fun i=>Fin.elim0 i) (Nat.one_le_of_lt (Nat.two_pow_pos _)) (Nat.one_le_of_lt (Nat.two_pow_pos _)) (fun i=>Fin.elim0 i) hValid hTail hParam

 have hTailOut:runTail (canonical twoB twoEquiv) (solvedGrid T) Finset.univ (fun i=>((Fin.elim0 i:ℕ):ℚ)/↑(1:ℕ)) (↑(1:ℕ)/↑(1:ℕ)) jobs [false]=expected:=by
   have hf:(fun i:Fin 0=>((Fin.elim0 i:ℕ):ℚ)/↑(1:ℕ))=(fun _=>1):=funext fun i=>Fin.elim0 i
   rw [hf,show (↑(1:ℕ):ℚ)/↑(1:ℕ)=1 by norm_num]
   exact directTail_exact T
 rw [hTailOut] at hRun
 have hr0:∀i:Fin 2,rad i.rev≤P:=fun i=>rad_upper twoB P hR hN (fun j=>Fin.elim0 j) i.rev
 have hr1:∀i:Fin 2,0<rad i.rev:=by
   intro i;fin_cases i
   · change 0<N;exact hNpos
   · change 0<R;exact hRpos
 have hQ':(Recount.recountWire req).length≤Q:=hQ
 obtain ⟨hj,hl,htail,hparam,hL,hU⟩:=full_sizes twoEquiv (Finset.univ:Finset (Fin r)) incidence P w Q 1 1 (fun i=>Fin.elim0 i) hR hN hr (fun i=>Fin.elim0 i) hQ
 have hL':L≤wordsP 0 P w Q:=hL
 have hM:=raw_budget_uniform (fun i:Fin 2=>rad i.rev) R N r P w L Q req res hr0 hr1 hR hN hr
   (by simpa [req,Recount.sourceRequests] using hr) hQ' (by simpa [res,Bitmap.mask_length] using hr)
 have hM':M≤rawBudgetP 0 P w (wordsP 0 P w Q) Q:=hM.trans (rawBudgetP_monoL 0 P w Q L _ hL')
 have hU':U≤ inputP 0 P w Q:=hU
 have hcost:=cycleBudget_mono 0 P L (wordsP 0 P w Q) U (inputP 0 P w Q) tailLimit (tailP 0 P) M (rawBudgetP 0 P w (wordsP 0 P w Q) Q) hL' hU' htail hM'
 have hclock:jobs.length*cost+2≤compactClock 0 P w Q:=by
   unfold compactClock loopP cost
   exact Nat.add_le_add_right (Nat.mul_le_mul (hJobs.trans hj) hcost) 2
 change t≤jobs.length*cost+2 at ht
 exact ⟨t,ht.trans hclock,hRun⟩


end SharpSparseBases.Algorithm.Binary.PivotAttemptCycle
