module
public import SharpSparseBases.AlgorithmMachinePivotAllCompact
public import SharpSparseBases.AlgorithmMachinePivotRawAttemptTape
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotAttemptCycle
open Turing Turing.TM2to1 CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
open SharpSparseBases.Algorithm WeightedGreedy PivotRawAttemptRoute PivotRawAttemptMachine LocalOdometer
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem encoded_all_one_tape (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
 (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
 (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hinc:∀c x,x∈incidence c↔x∈E c)
 (remaining:Finset (Fin C)) (S P D W w:ℕ) (midWeights:Fin d→ℕ)
 (hw:AxisCompactWidth.pivotWidth d S P≤w) (hwpos:0<w) (hP:P<2^w)
 (hD:0<D) (hR:R≤P) (hC:C≤P) (hN:N≤P) (hNpos:0<N)
 (hb:∀j,b j≤P) (hDsize:D≤2^AxisSelectedWeight.sourceWidth d S)
 (hW:W≤2^AxisSelectedWeight.sourceWidth d S) (hmids:∀i,midWeights i≤2^AxisSelectedWeight.sourceWidth d S):
 let order:=canonical b rz
 let jobs:=PivotParameterOrder.attempts R remaining.card order
 let labels:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
 let req:=Recount.sourceRequests labels incidence
 let res:=Bitmap.mask remaining
 let rad:=forwardRad R N b
 let weights:=WeightScan.rawWeights w (labels.map (PivotBaseDot.axisWeight D midWeights W))
 let tailLimit:=1+jobs.length*stepSize labels.length
 let paramLimit:=jobs.length*recordBudget d P+1
 let L:=wordLimit P w (LocalGridMembership.dims d R N b).prod labels.length (Recount.recountWire req).length weights.length tailLimit
 let U:=L+paramLimit
 let M:=rawBudgetP d P w L (Recount.recountWire req).length
 let cost:=cycleBudget d P L U tailLimit M
 let expected:=TrialList.queueWire ((allPivotTrials order E remaining (fun i=>(midWeights i:ℚ)/D) ((W:ℚ)/D)).reverse.map
   (fun t=>Recount.sourceRow labels t.box))
 ∃z:TapeCfg (@Alphabet d) (Control d) Register,∃ n≤SingletonTape.ordinaryClock U (jobs.length*cost+2) 4,
   TrCfg (cfg none none (state (staticWords rad C w W weights (Recount.recountWire req) res expected) [false])) z ∧
   Ticks (TM1.step (tr machine)) n
      (packedTape U (input (staticWords rad C w W weights (Recount.recountWire req) res [false]) (paramWire rz jobs))) z:=by
 intro order jobs labels req res rad weights tailLimit paramLimit L U M cost expected
 obtain ⟨n,hn,hRun⟩:=encoded_all b rz E incidence hinc remaining S P D W w midWeights hw hwpos hP hD hR hC hN hNpos hb hDsize hW hmids
 have hrem:remaining.card≤P:=(by simpa using Finset.card_le_univ remaining : remaining.card≤C).trans hC
 have hValid:∀q∈jobs,q.1≤P∧q.2.2.2≤P:=by
   intro q hq
   obtain ⟨hv,hs,hq'⟩:=jobs_valid order remaining.card q hq
   exact ⟨hv.trans hrem,by omega⟩
 have hparam:=param_length rz P jobs hR hb hValid
 change (paramWire rz jobs).length≤paramLimit at hparam
 have hrad:∀i,rad i≤P:=rad_upper b P hR hN hb
 have hRes:res.length=C:=by simp [res,Bitmap.mask]
 have hStatic:∀j,(staticWords rad C w W weights (Recount.recountWire req) res [false] j).length≤L:=by
   intro j
   cases j <;> simp [staticWords,protectedWords,rawWords,bits_length] <;>
     first | (unfold L wordLimit tailLimit;omega) | (rename_i i;have h:=hrad i;unfold L wordLimit;omega)
 have hU:Bounded (input (staticWords rad C w W weights (Recount.recountWire req) res [false]) (paramWire rz jobs)).stk U:=by
   intro j
   cases j with
   | static j=>exact (hStatic j).trans (by unfold U;omega)
   | decode j=>cases j with
     | header j=>cases j with
       | stream=>exact hparam.trans (by unfold U;omega)
       | _=>exact Nat.zero_le _
     | _=>exact Nat.zero_le _
   | _=>exact Nat.zero_le _
 have hn':n≤jobs.length*cost+2:=by
  change n≤jobs.length*cycleBudget d P L U tailLimit (rawBudget (fun i=>rad i.rev) R N C P w L req res)+2 at hn
  by_cases hj:jobs=[]
  · simpa [hj] using hn
  · obtain ⟨q,hq⟩:=List.exists_mem_of_ne_nil _ hj
    have hpos:∀i:Fin (d+2),0<rad i:=fun i=>Nat.zero_lt_of_lt (digit_fit b rz q.2.1 q.2.2.1 hNpos i)
    have hraw:=raw_budget_uniform (fun i=>rad i.rev) R N C P w L (Recount.recountWire req).length req res (fun i=>hrad i.rev) (fun i=>hpos i.rev)
      hR hN hC (by simpa [req,Recount.sourceRequests] using hC) le_rfl (hRes.le.trans hC)
    have hc:cycleBudget d P L U tailLimit (rawBudget (fun i=>rad i.rev) R N C P w L req res)≤cost:=by
      dsimp only [cost,M,cycleBudget];gcongr
    exact hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _)
 exact ordinary_run _ _ U n _ hU hn' hRun
theorem encoded_all_compact_one_tape (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
 (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
 (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hinc:∀c x,x∈incidence c↔x∈E c)
 (remaining:Finset (Fin C)) (S P D W w Q:ℕ) (midWeights:Fin d→ℕ)
 (hw:AxisCompactWidth.pivotWidth d S P≤w) (hwpos:0<w) (hP:P<2^w)
 (hD:0<D) (hR:R≤P) (hC:C≤P) (hN:N≤P) (hNpos:0<N)
 (hb:∀j,b j≤P) (hDsize:D≤2^AxisSelectedWeight.sourceWidth d S)
 (hW:W≤2^AxisSelectedWeight.sourceWidth d S) (hmids:∀i,midWeights i≤2^AxisSelectedWeight.sourceWidth d S)
 (hPos:∀i,0<forwardRad R N b i)
 (hQ:(Recount.recountWire (Recount.sourceRequests (GreedyBox.canonicalOrder (canonical b rz)) incidence)).length≤Q):
 let order:=canonical b rz
 let jobs:=PivotParameterOrder.attempts R remaining.card order
 let labels:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
 let req:=Recount.sourceRequests labels incidence
 let res:=Bitmap.mask remaining
 let rad:=forwardRad R N b
 let weights:=WeightScan.rawWeights w (labels.map (PivotBaseDot.axisWeight D midWeights W))
 let expected:=TrialList.queueWire ((allPivotTrials order E remaining (fun i=>(midWeights i:ℚ)/D) ((W:ℚ)/D)).reverse.map
   (fun t=>Recount.sourceRow labels t.box))

 ∃z:TapeCfg (@Alphabet d) (Control d) Register,∃n≤SingletonTape.ordinaryClock (inputP d P w Q) (compactClock d P w Q) 4,
   TrCfg (cfg none none (state (staticWords rad C w W weights (Recount.recountWire req) res expected) [false])) z ∧
   Ticks (TM1.step (tr machine)) n
      (packedTape (inputP d P w Q) (input (staticWords rad C w W weights (Recount.recountWire req) res [false]) (paramWire rz jobs))) z:=by
 intro order jobs labels req res rad weights expected
 let tailLimit:=1+jobs.length*stepSize labels.length
 let paramLimit:=jobs.length*recordBudget d P+1
 let L:=wordLimit P w (LocalGridMembership.dims d R N b).prod labels.length (Recount.recountWire req).length weights.length tailLimit
 let U:=L+paramLimit
 obtain ⟨n,hn,hRun⟩:=encoded_all_compact b rz E incidence hinc remaining S P D W w Q midWeights hw hwpos hP hD hR hC hN hNpos hb hDsize hW hmids hPos hQ
 have hrem:remaining.card≤P:=(by simpa using Finset.card_le_univ remaining : remaining.card≤C).trans hC
 have hValid:∀q∈jobs,q.1≤P∧q.2.2.2≤P:=by
   intro q hq
   obtain ⟨hv,hs,hq'⟩:=jobs_valid order remaining.card q hq
   exact ⟨hv.trans hrem,by omega⟩
 have hparam:=param_length rz P jobs hR hb hValid
 change (paramWire rz jobs).length≤paramLimit at hparam
 have hrad:∀i,rad i≤P:=rad_upper b P hR hN hb
 have hRes:res.length=C:=by simp [res,Bitmap.mask]
 have hStatic:∀j,(staticWords rad C w W weights (Recount.recountWire req) res [false] j).length≤L:=by
   intro j
   cases j <;> simp [staticWords,protectedWords,rawWords,bits_length] <;>
     first | (unfold L wordLimit tailLimit;omega) | (rename_i i;have h:=hrad i;unfold L wordLimit;omega)
 have hU:Bounded (input (staticWords rad C w W weights (Recount.recountWire req) res [false]) (paramWire rz jobs)).stk U:=by
   intro j
   cases j with
   | static j=>exact (hStatic j).trans (by unfold U;omega)
   | decode j=>cases j with
     | header j=>cases j with
       | stream=>exact hparam.trans (by unfold U;omega)
       | _=>exact Nat.zero_le _
     | _=>exact Nat.zero_le _
   | _=>exact Nat.zero_le _
 obtain ⟨hjobs,hlabels,htail,hparams,hL,hU'⟩:=full_sizes rz remaining incidence P w Q D W midWeights hR hN hC hb hQ
 have hB:Bounded (input (staticWords rad C w W weights (Recount.recountWire req) res [false]) (paramWire rz jobs)).stk (inputP d P w Q):=bound_mono hU hU'
 exact ordinary_run _ _ (inputP d P w Q) n _ hB hn hRun
end SharpSparseBases.Algorithm.Binary.PivotAttemptCycle
