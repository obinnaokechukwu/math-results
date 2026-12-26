module
public import WindowTexActualFixedLanePrefixMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- A future lane's ghost price cannot change an already reached
physical start. This is exact equality of the literal recursively
retagged actual bank configurations, with the same fixed tables. -/
theorem texActualLaneStartCostPrefixCongrMaterial {k q a b : Nat}
    (banks : Fin k→Table q a b) (launch : Fin q) (c : Configuration q a b)
    (cost other : Fin k→Nat) (n : Nat)
    (same : ∀ j : Fin k,j.val<n → cost j=other j) :
    texActualLaneStartMaterial banks launch cost c n=texActualLaneStartMaterial banks launch other c n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have prev := ih (fun j h=>same j (by omega))
    rw [texActualLaneStartMaterial,texActualLaneStartMaterial]
    by_cases hn : n<k
    · rw [dite_eq_left hn,dite_eq_left hn,prev,same ⟨n,hn⟩ (show (⟨n,hn⟩ : Fin k).val<n+1 from Nat.lt_succ_self n)]
    · rw [dite_eq_right hn,dite_eq_right hn,prev]

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Genuine measured induction over the fixed lanes. At each
actually reached physical input the provided physical invariant
proves existence of the next real positive measured cut. Extend
only this newly established ghost price, preserving all preceding
actual starts. No global cost function or future run is assumed. -/
theorem texActualFixedLaneExistentialMeasuredCostFoldMaterial {k q a b : Nat}
    (banks : Fin k→Table q a b) (g0 g1 launch : Fin q)
    (c : Configuration q a b) (ownsA ownsB : Int→Prop)
    (I : Nat→Configuration q a b→Prop) (cap : Nat)
    (base : I 0 c)
    (step : ∀ j : Fin k,∀ x,I j.val x → ∃ d,0<d ∧ d≤cap ∧
      let R:=run (banks j) x
      ((R d).state=g0∨(R d).state=g1) ∧
      (∀ t<d,(R t).state≠g0∧(R t).state≠g1) ∧
      (∀ t≤d,ownsA (R t).headA∧ownsB (R t).headB) ∧
      I (j.val+1) (phaseSpliceView launch (R d))) :
    ∃ cost : Fin k→Nat,
      (∀ j : Fin k,0<cost j ∧ cost j≤cap) ∧
      (∀ j : Fin k,let R:=run (banks j) (texActualLaneStartMaterial banks launch cost c j.val)
        ((R (cost j)).state=g0∨(R (cost j)).state=g1) ∧
        (∀ t<cost j,(R t).state≠g0∧(R t).state≠g1) ∧
        (∀ t≤cost j,ownsA (R t).headA∧ownsB (R t).headB)) ∧
      I k (texActualLaneStartMaterial banks launch cost c k) ∧
      texActualLaneClockMaterial cost k≤k*cap := by
  let F:=fun (n : Nat) (cost : Fin k→Nat)=>
    (∀ j : Fin k,j.val<n → 0<cost j ∧ cost j≤cap ∧
      let R:=run (banks j) (texActualLaneStartMaterial banks launch cost c j.val)
      ((R (cost j)).state=g0∨(R (cost j)).state=g1) ∧
      (∀ t<cost j,(R t).state≠g0∧(R t).state≠g1) ∧
      (∀ t≤cost j,ownsA (R t).headA∧ownsB (R t).headB)) ∧
    I n (texActualLaneStartMaterial banks launch cost c n)
  have finite (n : Nat) (hn : n≤k) : ∃ cost : Fin k→Nat,F n cost := by
    induction n with
    | zero=>
      exact ⟨fun _=>0,fun j h=>False.elim (Nat.not_lt_zero j.val h),base⟩
    | succ n ih=>
      have hn' : n<k := by omega
      obtain ⟨cost,old,inv⟩:=ih (by omega)
      let j : Fin k:=⟨n,hn'⟩
      let x:=texActualLaneStartMaterial banks launch cost c n
      obtain ⟨d,dPos,dCap,hit,early,visits,nextInv⟩:=step j x inv
      let next : Fin k→Nat:=fun l=>if l=j then d else cost l
      have prevCost (l : Fin k) (h : l.val<n) : next l=cost l := by
        have ne : l≠j := by intro eq; have v:=congrArg Fin.val eq; change l.val=n at v; omega
        exact ite_eq_right ne
      have atJ : next j=d := ite_eq_left rfl
      have prevStart (m : Nat) (h : m≤n) :
          texActualLaneStartMaterial banks launch next c m=texActualLaneStartMaterial banks launch cost c m :=
        texActualLaneStartCostPrefixCongrMaterial banks launch c next cost m (fun l hl=>prevCost l (hl.trans_le h))
      refine ⟨next,?_,?_⟩
      · intro l h
        by_cases same : l=j
        · subst l
          have stateEq : texActualLaneStartMaterial banks launch next c j.val=x := prevStart n le_rfl
          rw [atJ,stateEq]
          exact ⟨dPos,dCap,hit,early,visits⟩
        · have oldLt : l.val<n := by
            by_contra bad
            have eq : l.val=n := by omega
            exact same (Fin.ext eq)
          rw [prevCost l oldLt,prevStart l.val oldLt.le]
          exact old l oldLt
      · have reached : texActualLaneStartMaterial banks launch next c (n+1)=phaseSpliceView launch (run (banks j) x d) := by
          rw [texActualLaneStartMaterial,dite_eq_left hn']
          change phaseSpliceView launch (run (banks j) (texActualLaneStartMaterial banks launch next c n) (next j))=_
          rw [prevStart n le_rfl,atJ]
        rw [reached]
        exact nextInv
  obtain ⟨cost,all,final⟩:=finite k le_rfl
  have price (n : Nat) (hn : n≤k) : texActualLaneClockMaterial cost n≤n*cap := by
    induction n with
    | zero=>rw [texActualLaneClockMaterial,Nat.zero_mul]
    | succ n ih=>
      have lt : n<k := by omega
      rw [texActualLaneClockMaterial,dite_eq_left lt,Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (all ⟨n,lt⟩ lt).2.1
  exact ⟨cost,fun j=>⟨(all j j.isLt).1,(all j j.isLt).2.1⟩,fun j=>(all j j.isLt).2.2,final,price k le_rfl⟩

end TwoTapes.Physical.Preparation
