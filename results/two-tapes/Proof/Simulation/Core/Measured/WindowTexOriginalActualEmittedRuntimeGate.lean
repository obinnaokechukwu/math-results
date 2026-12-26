module
public import WindowTexActualMovingEmittedSlotTailAdvanceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Paid runtime emitted-slot gate; the local cycle is the actual measured writer followed by physical tail. -/
def texOriginalActualEmittedGateTable {a b : Nat}
    (cycle : Table 6 a b) (done : Fin 6) (stop : Fin a→Bool) : Table 8 a b :=
  fun q x y=>if h:q.val<2 then
    if q=0 then ⟨if stop x then 1 else phaseSpliceNewMode 2 (0:Fin 6),x,y,.stay,.stay⟩
    else ⟨q,x,y,.stay,.stay⟩
  else
    let i : Fin 6 := ⟨q.val-2,by have bound:=q.isLt; omega⟩
    let r := cycle i x y
    ⟨if r.state=done then 0 else phaseSpliceNewMode 2 r.state,
      r.writeA,r.writeB,r.moveA,r.moveB⟩

theorem texOriginalActualEmittedGateExactRow {a b : Nat}
    (cycle : Table 6 a b) (done : Fin 6) (stop : Fin a→Bool) (i : Fin 6) (x : Fin a) (y : Fin b) :
    let r := cycle i x y
    texOriginalActualEmittedGateTable cycle done stop (phaseSpliceNewMode 2 i) x y=
      ⟨if r.state=done then 0 else phaseSpliceNewMode 2 r.state,
        r.writeA,r.writeB,r.moveA,r.moveB⟩ := by
  intro r
  unfold texOriginalActualEmittedGateTable
  have above : ¬ (phaseSpliceNewMode 2 i).val<2 := by
    change ¬2+i.val<2
    omega
  rw [dite_eq_right above]
  have idx : (⟨(phaseSpliceNewMode 2 i).val-2,by have h:=(phaseSpliceNewMode 2 i).isLt; omega⟩ : Fin 6)=i := by
    apply Fin.ext
    change 2+i.val-2=i.val
    omega
  rw [idx]

/-- Exact mounting of the local physical emitted writer/tail cycle on the
same runtime looping table. No hand-specified reset time: the
first terminal of the real local run is the producing row. -/
theorem texOriginalActualEmittedGateMountCycle {a b : Nat}
    (cycle : Table 6 a b) (done : Fin 6) (stop : Fin a→Bool)
    (c : Configuration 6 a b) (entry : c.state=0)
    (flag : stop (c.tapeA c.headA)=false)
    (paid : Nat) (pp : 0<paid)
    (early : ∀ t<paid,(run (cycle) c t).state≠done)
    (hit : (run (cycle) c paid).state=done) :
    let T := texOriginalActualEmittedGateTable cycle done stop
    let start : Configuration 8 a b := ⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let R := run T start
    let z := run cycle c paid
    (∀ t<paid,R (1+t)=phaseSpliceNewCfg 2 (run cycle c t)) ∧
    R (1+paid)=⟨0,z.tapeA,z.tapeB,z.headA,z.headB⟩ ∧
    (∀ t<1+paid,(R t).state≠1) := by
  intro T start R z
  have echo {d : Nat} (tape : Int→Fin d) (w : Int) : overwrite tape w (tape w)=tape := by
    funext i
    by_cases eq : i=w<;>simp [overwrite,eq]
  have first : R 1=phaseSpliceNewCfg 2 c := by
    change step T start=_
    unfold step
    dsimp only [T,start,texOriginalActualEmittedGateTable]
    rw [dite_eq_left (by decide),ite_eq_left rfl,flag,ite_eq_right Bool.false_ne_true,echo,echo]
    change (⟨phaseSpliceNewMode 2 (0:Fin 6),c.tapeA,c.tapeB,c.headA+0,c.headB+0⟩ : Configuration 8 a b)=
      ⟨phaseSpliceNewMode 2 c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩
    rw [entry,Int.add_zero,Int.add_zero]
  have one (t : Nat) :
      step T (phaseSpliceNewCfg 2 (run cycle c t))=
      if (run cycle c (t+1)).state=done then
        ⟨0,(run cycle c (t+1)).tapeA,(run cycle c (t+1)).tapeB,(run cycle c (t+1)).headA,(run cycle c (t+1)).headB⟩
      else phaseSpliceNewCfg 2 (run cycle c (t+1)) := by
    let y := run cycle c t
    have row := texOriginalActualEmittedGateExactRow cycle done stop y.state (y.tapeA y.headA) (y.tapeB y.headB)
    change step T (phaseSpliceNewCfg 2 y)=_
    unfold step
    dsimp only [phaseSpliceNewCfg,Configuration.state,Configuration.tapeA,Configuration.tapeB,Configuration.headA,Configuration.headB]
    have rowExact : T (phaseSpliceNewMode 2 y.state) (y.tapeA y.headA) (y.tapeB y.headB)=
        ⟨if (cycle y.state (y.tapeA y.headA) (y.tapeB y.headB)).state=done then 0 else phaseSpliceNewMode 2 (cycle y.state (y.tapeA y.headA) (y.tapeB y.headB)).state,
          (cycle y.state (y.tapeA y.headA) (y.tapeB y.headB)).writeA,(cycle y.state (y.tapeA y.headA) (y.tapeB y.headB)).writeB,
          (cycle y.state (y.tapeA y.headA) (y.tapeB y.headB)).moveA,(cycle y.state (y.tapeA y.headA) (y.tapeB y.headB)).moveB⟩ := row
    rw [rowExact]
    change _=if (step cycle y).state=done then
        ⟨0,(step cycle y).tapeA,(step cycle y).tapeB,(step cycle y).headA,(step cycle y).headB⟩
      else phaseSpliceNewCfg 2 (step cycle y)
    by_cases hitDone : (cycle y.state (y.tapeA y.headA) (y.tapeB y.headB)).state=done
    · dsimp only [step,phaseSpliceNewCfg]
      simp only [hitDone,ite_true]
    · dsimp only [step,phaseSpliceNewCfg]
      simp only [hitDone,ite_false]
  have paidPrefix (t : Nat) (ht : t<paid) : R (1+t)=phaseSpliceNewCfg 2 (run cycle c t) := by
    induction t with
    | zero => exact first
    | succ t ih =>
      change step T (R (1+t))=_
      rw [ih (by omega),one t,ite_eq_right (early (t+1) ht)]
  have final : R (1+paid)=⟨0,z.tapeA,z.tapeB,z.headA,z.headB⟩ := by
    have time : paid-1+1=paid := by omega
    have row := one (paid-1)
    rw [time,ite_eq_left hit] at row
    rw [←time]
    change step T (R (1+(paid-1)))=_
    rw [paidPrefix (paid-1) (by omega)]
    exact row
  refine ⟨paidPrefix,final,?_⟩
  intro t ht eq
  by_cases zero : t=0
  · subst t
    exact (by decide : (0:Fin 8)≠1) eq
  · have index : t-1<paid := by omega
    have h := paidPrefix (t-1) index
    have tt : 1+(t-1)=t := by omega
    rw [tt] at h
    rw [h] at eq
    have v := congrArg Fin.val eq
    change 2+(run cycle c (t-1)).state.val=1 at v
    omega

/-- Test the true first-nonemitted flag and stop after one paid echo
row. No digit is modified at the stop. -/
theorem texOriginalActualEmittedGateStops {a b : Nat}
    (cycle : Table 6 a b) (done : Fin 6) (stop : Fin a→Bool)
    (c : Configuration 8 a b) (entry : c.state=0) (flag : stop (c.tapeA c.headA)=true) :
    run (texOriginalActualEmittedGateTable cycle done stop) c 1=⟨1,c.tapeA,c.tapeB,c.headA,c.headB⟩ := by
  have echo {d : Nat} (tape : Int→Fin d) (w : Int) : overwrite tape w (tape w)=tape := by
    funext i
    by_cases eq : i=w <;> simp [overwrite,eq]
  change step (texOriginalActualEmittedGateTable cycle done stop) c=_
  unfold step
  dsimp only [texOriginalActualEmittedGateTable]
  rw [entry,dite_eq_left (by decide),ite_eq_left rfl,flag,ite_eq_left rfl,echo,echo]
  change (⟨1,c.tapeA,c.tapeB,c.headA+0,c.headB+0⟩ : Configuration 8 a b)=_
  rw [Int.add_zero,Int.add_zero]


end TwoTapes.Physical.Preparation
