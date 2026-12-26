module
public import SharpSparseBases.AlgorithmMachinePivotRawPreparedSource
public import SharpSparseBases.AlgorithmMachinePivotAllCompact
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotRawPrepared
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm PivotRawAttemptRoute PivotRawAttemptMachine
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_source_compact (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
 (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
 (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hinc:∀c x,x∈incidence c↔x∈E c)
 (remaining:Finset (Fin C)) (S P D W w Q:ℕ) (midWeights:Fin d→ℕ)
 (hw:AxisCompactWidth.pivotWidth d S P≤w) (hwpos:0<w) (hP:P<2^w)
 (hD:0<D) (hRpos:0<R) (hR:R≤P) (hC:C≤P) (hN:N≤P) (hNpos:0<N)
 (hb:∀j,b j≤P) (hbp:∀j,0<b j) (hDsize:D≤2^AxisSelectedWeight.sourceWidth d S)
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
 let tailLimit:=1+jobs.length*PivotAttemptCycle.stepSize labels.length
 let paramLimit:=jobs.length*PivotAttemptCycle.recordBudget d P+1
 let L:=PivotAttemptCycle.wordLimit P w (LocalGridMembership.dims d R N b).prod labels.length (Recount.recountWire req).length weights.length tailLimit
 let U:=L+paramLimit
 let M:=PivotAttemptCycle.rawBudget (fun i=>rad i.rev) R N C P w L req res
 let _cost:=PivotAttemptCycle.cycleBudget d P L U tailLimit M
 let raw:=PivotRawStatic.inputWords rad C w W weights (Recount.recountWire req) res
 let ready:=PivotRawStatic.seedWords raw
 let expected:=TrialList.queueWire ((allPivotTrials order E remaining (fun i=>(midWeights i:ℚ)/D) ((W:ℚ)/D)).reverse.map
   (fun t=>Recount.sourceRow labels t.box))
 ∃t≤paramBudget d P+(2*w+5+PivotAllFanout.price PivotRawStatic.route ready)+PivotAttemptCycle.compactClock d P w Q+1,∃z,
   Ticks (TM2.step machine) t (input raw) ⟨none,none,z⟩ ∧ z (outKey d)=expected ∧
   (∀k,k≠.oneRev→k≠.sentinel→z (.raw k)=raw k):=by
  intro order jobs labels req res rad weights tailLimit paramLimit L U M cost raw ready expected
  obtain ⟨t,ht,a,hPRun,hStream,hRad,hRes⟩:=parameter_source b rz remaining P hRpos hR hN hC hb hbp
  obtain ⟨n,hn,hLoop⟩:=PivotAttemptCycle.encoded_all_compact b rz E incidence hinc remaining S P D W w Q midWeights
    hw hwpos hP hD hR hC hN hNpos hb hDsize hW hmids hPos hQ
  obtain ⟨z,hZ,hOut,hFrame⟩:=encoded_attach rad C w W weights (Recount.recountWire req) res
    (PivotAttemptCycle.paramWire rz jobs) expected t n a hPRun hStream hRad hRes hLoop
  refine ⟨_,?_,z,hZ,hOut,hFrame⟩
  change n≤PivotAttemptCycle.compactClock d P w Q at hn
  change t+(2*w+5+PivotAllFanout.price PivotRawStatic.route ready)+n+1≤_
  omega
end SharpSparseBases.Algorithm.Binary.PivotRawPrepared
