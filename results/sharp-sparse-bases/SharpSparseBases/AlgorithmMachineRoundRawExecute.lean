module
public import SharpSparseBases.AlgorithmMachineRoundFeedbackSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RoundRawHandoff
open Turing StackLinker ConditionalTM2 ClearedRound
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_host_feedback {P:Type}
    (tag:RoundFeedbackKernel.Phase→P) (finish:Option Bool→P)
    (parent:P→TM2.Stmt (fun _:Bank d=>Bool) P (Option Bool))
    (hcode:∀q,parent (tag q)=relocate (layout d) tag finish (RoundFeedbackKernel.machine q))
    (s:Bank d→List Bool) (side:Bool) (u:ℕ) (order:List (Recount.Label R N Z)) (ho:∀q,q∈order) (hnd:order.Nodup)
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
    project (layout d) s=DynamicLoop.owners side (DynamicRound.base (Recount.sourceRow order current) [] (TrialList.queueWire boxes) static) [] →
    ∃ best,bestTrial remaining ts=some best ∧
      ∃ n≤1+DynamicRound.clock u M D order.length C boxes.length countRecords residual weights requests+(2*(2*u+1)+3)+1,∃ z,
        Ticks (TM2.step parent) n ⟨some (tag (.seed side)),none,s⟩ ⟨some (finish none),none,z⟩ ∧
        project (layout d) z=DynamicLoop.owners (!side) (DynamicRound.base
            (Recount.sourceRow order (unionGridBox current best.box)) [] []
            (TrialEvaluate.staticWords (2*u+1) D weights requests (Bitmap.mask (remaining\best.marks)))) [] ∧
        (∀ j,(∀k,j≠slot k)→z j=s j):=by
  intro M boxes residual requests weights static countRecords hs
  obtain ⟨best,hbest,n,hn,hrun⟩:=RoundFeedbackKernel.encoded_source_kernel side u order ho hnd weight D costMid costLast hDpos hWeight E incidence hinc
    current remaining ts hmark hcost hnum hC hD hden hpos
  obtain ⟨z,hT,hP,hF⟩:=halt_to_next (layout d) tag finish RoundFeedbackKernel.machine parent hcode hrun
    (b:=⟨some (tag (.seed side)),none,s⟩) (by exact ⟨rfl,rfl,hs⟩)
  exact ⟨best,hbest,n,hn,z,hT,hP,hF⟩

end SharpSparseBases.Algorithm.Binary.RoundRawHandoff
