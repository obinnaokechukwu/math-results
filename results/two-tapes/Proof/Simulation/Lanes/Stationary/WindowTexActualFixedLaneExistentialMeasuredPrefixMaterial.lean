module
public import WindowTexActualFixedLaneExistentialMeasuredCostFoldMaterial
public import WindowTexActualFixedLanePrefixMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The genuine causally obtained lane costs now qualify the original literal full fixed lane prefix. Exact final physical retag satisfies the same actual invariant, and the actual prefix firstness/visits and clock are verified together. -/
theorem texActualFixedLaneExistentialMeasuredPrefixMaterial {k q a b : Nat}
    (banks : Fin k→Table q a b) (g0 g1 launch : Fin q)
    (c : Configuration q a b) (ownsA ownsB : Int→Prop)
    (I : Nat→Configuration q a b→Prop) (cap : Nat) (hk : 0<k)
    (base : I 0 c)
    (step : ∀ j : Fin k,∀ x,I j.val x → ∃ d,0<d ∧ d≤cap ∧
      let R:=run (banks j) x
      ((R d).state=g0∨(R d).state=g1) ∧
      (∀ t<d,(R t).state≠g0∧(R t).state≠g1) ∧
      (∀ t≤d,ownsA (R t).headA∧ownsB (R t).headB) ∧
      I (j.val+1) (phaseSpliceView launch (R d))) :
    ∃ cost : Fin k→Nat,
      let n:=k-1
      let T:=texActualFixedLanePrefixTableMaterial banks g0 g1 launch n (by omega)
      let seed:=texActualFixedLanePrefixSeedMaterial c n
      let paid:=texActualLaneClockMaterial cost (n+1)
      let R:=run T seed
      (∀ j : Fin k,0<cost j ∧ cost j≤cap) ∧
      (∀ j : Fin k,let R:=run (banks j) (texActualLaneStartMaterial banks launch cost c j.val)
        ((R (cost j)).state=g0∨(R (cost j)).state=g1) ∧
        (∀ t<cost j,(R t).state≠g0∧(R t).state≠g1) ∧
        (∀ t≤cost j,ownsA (R t).headA∧ownsB (R t).headB)) ∧
      ((R paid).state=phaseSpliceNewMode (q*n) g0∨(R paid).state=phaseSpliceNewMode (q*n) g1) ∧
      (∀ t<paid,(R t).state≠phaseSpliceNewMode (q*n) g0 ∧ (R t).state≠phaseSpliceNewMode (q*n) g1) ∧
      (∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB) ∧
      I k (phaseSpliceView launch (R paid)) ∧ paid≤k*cap := by
  obtain ⟨cost,caps,measured,final,price⟩:=texActualFixedLaneExistentialMeasuredCostFoldMaterial
    banks g0 g1 launch c ownsA ownsB I cap base step
  refine ⟨cost,?_⟩
  intro n T seed paid R
  obtain ⟨endEq,hit,early,visits⟩:=texActualFixedLanePrefixMeasuredMaterial banks g0 g1 launch cost (fun j=>(caps j).1)
    c ownsA ownsB measured n (by dsimp [n]; omega)
  have nk : n+1=k := by dsimp [n]; omega
  have hlt : n<k := by dsimp [n]; omega
  let finalLocal:=run (banks ⟨n,hlt⟩) (texActualLaneStartMaterial banks launch cost c n) (cost ⟨n,hlt⟩)
  have finalEq : R paid=phaseSpliceNewCfg (q*n) finalLocal := endEq
  have startEq : texActualLaneStartMaterial banks launch cost c k=phaseSpliceView launch finalLocal := by
    have stepEq : texActualLaneStartMaterial banks launch cost c (n+1)=phaseSpliceView launch finalLocal := by
      rw [texActualLaneStartMaterial,dite_eq_left hlt]
    exact (congrArg (texActualLaneStartMaterial banks launch cost c) nk.symm).trans stepEq
  have actualStart : phaseSpliceView launch (R paid)=texActualLaneStartMaterial banks launch cost c k := by
    rw [finalEq,startEq]
    rfl
  have finalInv : I k (phaseSpliceView launch (R paid)) := by rw [actualStart]; exact final
  have priceBound : paid≤k*cap := by
    change texActualLaneClockMaterial cost (n+1)≤k*cap
    rw [nk]
    exact price
  exact ⟨caps,measured,hit,early,visits,finalInv,priceBound⟩

end TwoTapes.Physical.Preparation
