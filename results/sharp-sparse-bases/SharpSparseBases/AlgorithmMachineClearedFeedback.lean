module
public import SharpSparseBases.AlgorithmMachineClearedRound
public import SharpSparseBases.AlgorithmMachineDynamicLoop
public import SharpSparseBases.AlgorithmMachineRawRationalWeightSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
open Turing ConditionalTM2
namespace ClearedRound
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_feedback_round (side:Bool) (u:ℕ) (order:List (Recount.Label R N Z)) (ho:∀q,q∈order) (hnd:order.Nodup)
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
      ∃ n≤1+DynamicRound.clock u M D order.length C boxes.length countRecords residual weights requests+2*(2*u+1)+2,
        Ticks (TM2.step DynamicLoop.machine) n
          (DynamicLoop.state (some (.seed side)) none
            (DynamicLoop.owners side (DynamicRound.base (Recount.sourceRow order current) [] (TrialList.queueWire boxes) static) []))
          (DynamicLoop.clean (!side) (some (.next (!side))) none
            (Recount.sourceRow order (unionGridBox current best.box)) []
            (TrialEvaluate.staticWords (2*u+1) D weights requests (Bitmap.mask (remaining\best.marks)))) := by
  intro M boxes residual requests weights static countRecords
  let f:=sourceRecord order weight D remaining
  obtain ⟨best,hbest,n,hn,hrun⟩:=encoded_source_round u order ho hnd weight D costMid costLast hDpos hWeight E incidence hinc
    current remaining ts hmark hcost hnum hC hD hden hpos
  have hseed:=ticks_one (DynamicLoop.seedStep side (Recount.sourceRow order current) (TrialList.queueWire boxes) [] static)
  have hLift:Ticks (TM2.step DynamicLoop.machine) n
      (DynamicLoop.state (some (.run side (.evaluate .next))) none
        (DynamicLoop.owners side (DynamicRound.base (Recount.sourceRow order current) [false] (TrialList.queueWire boxes) static) []))
      (DynamicLoop.state (some (.clear side false)) none
        (DynamicLoop.owners side (DynamicRound.terminalOwners (2*u+1) (f best)
          (Recount.sourceRow order (unionGridBox current best.box)) (Bitmap.mask (remaining\best.marks)) static) [])):=by
    apply DynamicLoop.liftExact (DynamicLoop.runLayout side) (DynamicLoop.Phase.run side) (fun _=>.clear side false)
      DynamicRound.machine (fun _=>rfl) hrun
    · refine ⟨rfl,rfl,?_⟩;funext k
      change List.map id (DynamicRound.base _ _ _ _ (DynamicLoop.swap side (DynamicLoop.swap side k)))=_
      rw [List.map_id,DynamicLoop.swap_inv];rfl
    · funext k
      change List.map id (DynamicRound.terminalOwners _ _ _ _ _ (DynamicLoop.swap side (DynamicLoop.swap side k)))=_
      rw [List.map_id,DynamicLoop.swap_inv]
    · intro j hj
      cases j with
      | inner k=>exact (hj (DynamicLoop.swap side k) (by change DynamicLoop.Bank.inner k=DynamicLoop.Bank.inner (DynamicLoop.swap side (DynamicLoop.swap side k));rw [DynamicLoop.swap_inv])).elim
      | _=>rfl
  have hclear:=DynamicLoop.clearRun side (bits (2*u+1) (f best).num) (bits (2*u+1) (f best).den)
    (Recount.sourceRow order (unionGridBox current best.box)) (Bitmap.mask (remaining\best.marks)) [] static
  unfold DynamicLoop.dirty at hclear
  rw [DynamicLoop.dirtyInner_exact,DynamicLoop.static_update] at hclear
  simp only [bits_length] at hclear
  have ht:n≤DynamicRound.clock u M D order.length C boxes.length countRecords residual weights requests:=hn
  refine ⟨best,hbest,_,?_,ticks_join (ticks_join hseed hLift) hclear⟩
  omega

end ClearedRound
end SharpSparseBases.Algorithm.Binary
