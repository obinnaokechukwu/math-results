module
public import SharpSparseBases.AlgorithmMachinePivotAllClock
public import SharpSparseBases.AlgorithmMachinePivotRawAttemptTape
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotAttemptCycle
open SharpSparseBases.Algorithm WeightedGreedy
open PivotRawAttemptMachine PivotRawAttemptRoute LocalOdometer
open Turing ConditionalTM2
def compactClock (d P w Q:ℕ):ℕ:=loopP d P w Q (rawBudgetP d P w (wordsP d P w Q) Q)
theorem rawBudgetP_monoL (d P w Q L L':ℕ) (h:L≤L'):
 rawBudgetP d P w L Q≤rawBudgetP d P w L' Q:=by
 unfold rawBudgetP rawBudgetAux PivotDensePrepared.densePriceP PivotDensePrepared.markP PivotIntersectionScan.pairClockBound PivotRowLoop.rowClock WeightScan.clock
 dsimp only
 gcongr

variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
set_option linter.unusedVariables false in
set_option maxHeartbeats 4000000 in
theorem encoded_all_compact (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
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
 let tailLimit:=1+jobs.length*stepSize labels.length
 let paramLimit:=jobs.length*recordBudget d P+1
 let L:=wordLimit P w (LocalGridMembership.dims d R N b).prod labels.length (Recount.recountWire req).length weights.length tailLimit
 let U:=L+paramLimit
 let M:=rawBudget (fun i=>rad i.rev) R N C P w L req res
 let cost:=cycleBudget d P L U tailLimit M
 let expected:=TrialList.queueWire ((allPivotTrials order E remaining (fun i=>(midWeights i:ℚ)/D) ((W:ℚ)/D)).reverse.map
   (fun t=>Recount.sourceRow labels t.box))
 ∃t≤compactClock d P w Q,Ticks (TM2.step machine) t
  (input (staticWords rad C w W weights (Recount.recountWire req) res [false]) (paramWire rz jobs))
  (cfg none none (state (staticWords rad C w W weights (Recount.recountWire req) res expected) [false])):=by
 intro order jobs labels req res rad weights tailLimit paramLimit L U M cost expected
 obtain ⟨t,ht,hRun⟩:=encoded_all b rz E incidence hinc remaining S P D W w midWeights hw hwpos hP hD hR hC hN hNpos hb hDsize hW hmids
 have hRad:∀i:Fin (d+2),rad i.rev≤P:=fun i=>rad_upper b P hR hN hb i.rev
 have hPos':∀i:Fin (d+2),0<rad i.rev:=fun i=>hPos i.rev
 obtain ⟨hj,hl,htail,hparam,hL,hU⟩:=full_sizes rz remaining incidence P w Q D W midWeights hR hN hC hb hQ
 have hM:=raw_budget_uniform (fun i=>rad i.rev) R N C P w L Q req res hRad hPos' hR hN hC
    (by simpa [req,Recount.sourceRequests] using hC) hQ (by simpa [res,Bitmap.mask_length] using hC)
 have hM':M≤rawBudgetP d P w (wordsP d P w Q) Q:=hM.trans (rawBudgetP_monoL d P w Q L _ hL)
 have hf:=full_clock_le rz remaining incidence P w Q D W (rawBudgetP d P w (wordsP d P w Q) Q) midWeights hR hN hC hb hQ hM'
 exact ⟨t,ht.trans hf,hRun⟩
end SharpSparseBases.Algorithm.Binary.PivotAttemptCycle
