module
public import SharpSparseBases.AlgorithmMachineRoundFeedbackKernel
public import SharpSparseBases.AlgorithmMachineClearedRoundWidth
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RoundFeedbackKernel
open Turing StackLinker ConditionalTM2 ClearedRound
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_source_kernel (side:Bool) (u:ℕ) (order:List (Recount.Label R N Z)) (ho:∀q,q∈order) (hnd:order.Nodup)
    (weight:Recount.Label R N Z→ℕ) (D:ℕ) (costMid:Fin d→ℚ) (costLast:ℚ)
    (hDpos:0<D) (hWeight:∀q,(weight q:ℚ)/D=WeightScan.labelCost costMid costLast q)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c)
    (current:GridBox R N Z) (remaining:Finset (Fin C)) (ts:List (Trial (Fin C) (GridBox R N Z)))
    (hmark:∀t∈ts,∀ c,c∈t.marks ↔ c∈remaining ∧ boxCovers E t.box c)
    (hcost:∀t∈ts,t.cost=gridBoxCost costMid costLast t.box)
    (hnum:∀t∈ts,(sourceRecord order weight D remaining t).num<2^u)
    (hC:C<2^u) (hD:D<2^u)
    (hden:∀t∈ts,(sourceRecord order weight D remaining t).den<2^u)
    (hpos:∃t∈ts,0<(newlyServed remaining t).card) :
    let M:=2*order.length+2*C+2
    let boxes:=TrialList.sourceBoxes order ts
    let residual:=Bitmap.mask remaining
    let requests:=Recount.sourceRequests order incidence
    let weights:=order.map (weight)
    let static:=TrialEvaluate.staticWords (2*u+1) D weights requests residual
    let countRecords:=(sourceRecords order weight D remaining ts).length-1
    ∃ best,bestTrial remaining ts=some best ∧
      ∃ n≤1+DynamicRound.clock u M D order.length C boxes.length countRecords residual weights requests+(2*(2*u+1)+3)+1,
        Ticks (TM2.step machine) n
          (cfg (some (.seed side)) none (DynamicLoop.owners side (DynamicRound.base (Recount.sourceRow order current) [] (TrialList.queueWire boxes) static) []))
          (cfg none none (DynamicLoop.owners (!side) (DynamicRound.base
            (Recount.sourceRow order (unionGridBox current best.box)) [] []
            (TrialEvaluate.staticWords (2*u+1) D weights requests (Bitmap.mask (remaining\best.marks)))) [])) := by
  intro M boxes residual requests weights static countRecords
  obtain ⟨best,hbest,n,hn,hrun⟩:=ClearedRound.encoded_source_round u order ho hnd weight D costMid costLast hDpos hWeight E incidence hinc
    current remaining ts hmark hcost hnum hC hD hden hpos
  have H:=encoded_kernel side n (2*u+1) (Recount.sourceRow order current) (TrialList.queueWire boxes)
    (Recount.sourceRow order (unionGridBox current best.box)) (Bitmap.mask (remaining\best.marks)) static
    (sourceRecord order weight D remaining best) hrun
  change n≤DynamicRound.clock u M D order.length C boxes.length countRecords residual weights requests at hn
  rw [DynamicLoop.static_update] at H
  exact ⟨best,hbest,_,by omega,H⟩

end SharpSparseBases.Algorithm.Binary.RoundFeedbackKernel
