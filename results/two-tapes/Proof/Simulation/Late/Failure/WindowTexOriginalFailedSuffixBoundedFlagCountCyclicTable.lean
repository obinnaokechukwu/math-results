module
public import WindowTexOriginalFailedSuffixBoundedCountCycleMeasured
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/- The complete actual original measured nonlast branch is reused
as a short cycle from arithmetic-low: its only B seeks are inside
the actual u corridor. This once-fixed gate/branch table therefore
has 21 states and no depth-dependent controller. -/
/-- Runtime physical flag, not a control list or virtual ordinal.
Mode0 examines the actual current slot low (A). True stops with
both heads held, false enters the real counter/next-low cycle.
Only the actual local producing row returns to mode0. -/
def texOriginalFailedSuffixBoundedFlagCountTable {a b raw : Nat}
    (F : TexSlotCounterLens b raw) (guide : Fin b→Bool) (low homeA stop : Fin a→Bool) (homeB : Fin raw→Bool) : Table 21 a b :=
  fun q x y=>if h:q.val<2 then
    if q=0 then ⟨if stop x then 1 else phaseSpliceNewMode 2 (0:Fin 19),x,y,.stay,.stay⟩
    else ⟨q,x,y,.stay,.stay⟩
  else
    let i : Fin 19 := ⟨q.val-2,by have bound:=q.isLt; omega⟩
    let r := texOriginalFailedSuffixBoundedCountCycle F guide low homeA homeB i x y
    ⟨if r.state=texOriginalFailedSuffixBoundedCountDone then 0 else phaseSpliceNewMode 2 r.state,
      r.writeA,r.writeB,r.moveA,r.moveB⟩

theorem texOriginalFailedSuffixBoundedFlagCountCycleExactRow {a b raw : Nat}
    (F : TexSlotCounterLens b raw) (guide : Fin b→Bool) (low homeA stop : Fin a→Bool) (homeB : Fin raw→Bool) (i : Fin 19) (x : Fin a) (y : Fin b) :
    let r := texOriginalFailedSuffixBoundedCountCycle F guide low homeA homeB i x y
    texOriginalFailedSuffixBoundedFlagCountTable F guide low homeA stop homeB (phaseSpliceNewMode 2 i) x y=
      ⟨if r.state=texOriginalFailedSuffixBoundedCountDone then 0 else phaseSpliceNewMode 2 r.state,
        r.writeA,r.writeB,r.moveA,r.moveB⟩ := by
  intro r
  unfold texOriginalFailedSuffixBoundedFlagCountTable
  have above : ¬ (phaseSpliceNewMode 2 i).val<2 := by
    change ¬2+i.val<2
    omega
  rw [dite_eq_right above]
  have idx : (⟨(phaseSpliceNewMode 2 i).val-2,by have h:=(phaseSpliceNewMode 2 i).isLt; omega⟩ : Fin 19)=i := by
    apply Fin.ext
    change 2+i.val-2=i.val
    omega
  rw [idx]

/-- Exact mounting of the local physical counter/nav cycle on the
same runtime looping table. No hand-specified reset time: the
first terminal of the real local run is the producing row. -/
theorem texOriginalFailedSuffixBoundedFlagCountMountCycle {a b raw : Nat}
    (F : TexSlotCounterLens b raw) (guide : Fin b→Bool) (low homeA stop : Fin a→Bool) (homeB : Fin raw→Bool)
    (c : Configuration 19 a b) (entry : c.state=0)
    (flag : stop (c.tapeA c.headA)=false)
    (paid : Nat) (pp : 0<paid)
    (early : ∀ t<paid,(run (texOriginalFailedSuffixBoundedCountCycle F guide low homeA homeB) c t).state≠texOriginalFailedSuffixBoundedCountDone)
    (hit : (run (texOriginalFailedSuffixBoundedCountCycle F guide low homeA homeB) c paid).state=texOriginalFailedSuffixBoundedCountDone) :
    let cycle := texOriginalFailedSuffixBoundedCountCycle F guide low homeA homeB
    let T := texOriginalFailedSuffixBoundedFlagCountTable F guide low homeA stop homeB
    let start : Configuration 21 a b := ⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let R := run T start
    let z := run cycle c paid
    (∀ t<paid,R (1+t)=phaseSpliceNewCfg 2 (run cycle c t)) ∧
    R (1+paid)=⟨0,z.tapeA,z.tapeB,z.headA,z.headB⟩ ∧
    (∀ t<1+paid,(R t).state≠1) := by
  intro cycle T start R z
  have echo {d : Nat} (tape : Int→Fin d) (w : Int) : overwrite tape w (tape w)=tape := by
    funext i
    by_cases eq : i=w<;>simp [overwrite,eq]
  have first : R 1=phaseSpliceNewCfg 2 c := by
    change step T start=_
    unfold step
    dsimp only [T,start,texOriginalFailedSuffixBoundedFlagCountTable]
    rw [dite_eq_left (by decide),ite_eq_left rfl,flag,ite_eq_right Bool.false_ne_true,echo,echo]
    cases c with
    | mk state tapeA tapeB headA headB =>
      change state=0 at entry
      subst state
      simp [phaseSpliceNewCfg,Motion.delta]
  have one (t : Nat) :
      step T (phaseSpliceNewCfg 2 (run cycle c t))=
      if (run cycle c (t+1)).state=texOriginalFailedSuffixBoundedCountDone then
        ⟨0,(run cycle c (t+1)).tapeA,(run cycle c (t+1)).tapeB,(run cycle c (t+1)).headA,(run cycle c (t+1)).headB⟩
      else phaseSpliceNewCfg 2 (run cycle c (t+1)) := by
    let y := run cycle c t
    have row := texOriginalFailedSuffixBoundedFlagCountCycleExactRow F guide low homeA stop homeB y.state (y.tapeA y.headA) (y.tapeB y.headB)
    change step T (phaseSpliceNewCfg 2 y)=_
    unfold step
    dsimp only [phaseSpliceNewCfg,Configuration.state,Configuration.tapeA,Configuration.tapeB,Configuration.headA,Configuration.headB]
    change T (phaseSpliceNewMode 2 y.state) (y.tapeA y.headA) (y.tapeB y.headB)=_ at row
    rw [row]
    let next:=step cycle y
    change (⟨if next.state=texOriginalFailedSuffixBoundedCountDone then 0 else phaseSpliceNewMode 2 next.state,
      next.tapeA,next.tapeB,next.headA,next.headB⟩ : Configuration 21 a b)=
      if next.state=texOriginalFailedSuffixBoundedCountDone then
        ⟨0,next.tapeA,next.tapeB,next.headA,next.headB⟩ else phaseSpliceNewCfg 2 next
    by_cases done : next.state=texOriginalFailedSuffixBoundedCountDone
    · simp [done]
    · simp [done,phaseSpliceNewCfg]
  have prefRun (t : Nat) (ht : t<paid) : R (1+t)=phaseSpliceNewCfg 2 (run cycle c t) := by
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
    rw [prefRun (paid-1) (by omega)]
    exact row
  refine ⟨prefRun,final,?_⟩
  intro t ht eq
  by_cases zero : t=0
  · subst t
    exact (by decide : (0:Fin 21)≠1) eq
  · have index : t-1<paid := by omega
    have h := prefRun (t-1) index
    have tt : 1+(t-1)=t := by omega
    rw [tt] at h
    rw [h] at eq
    have v := congrArg Fin.val eq
    change 2+(run cycle c (t-1)).state.val=1 at v
    omega

/-- Test the true first-nonemitted flag and stop after one paid echo
row. No digit is modified at the stop. -/
theorem texOriginalFailedSuffixBoundedFlagCountStops {a b raw : Nat}
    (F : TexSlotCounterLens b raw) (guide : Fin b→Bool) (low homeA stop : Fin a→Bool) (homeB : Fin raw→Bool)
    (c : Configuration 21 a b) (entry : c.state=0) (flag : stop (c.tapeA c.headA)=true) :
    run (texOriginalFailedSuffixBoundedFlagCountTable F guide low homeA stop homeB) c 1=⟨1,c.tapeA,c.tapeB,c.headA,c.headB⟩ := by
  let T:=texOriginalFailedSuffixBoundedFlagCountTable F guide low homeA stop homeB
  have row : T c.state (c.tapeA c.headA) (c.tapeB c.headB)=⟨1,c.tapeA c.headA,c.tapeB c.headB,.stay,.stay⟩ := by
    unfold T
    rw [entry]
    simp [texOriginalFailedSuffixBoundedFlagCountTable,flag]
  have echo {d : Nat} (tape : Int→Fin d) (w : Int) : overwrite tape w (tape w)=tape := by
    funext i
    by_cases eq : i=w <;> simp [overwrite,eq]
  change step T c=_
  unfold step
  dsimp only
  rw [row]
  change (⟨1,overwrite c.tapeA c.headA (c.tapeA c.headA),overwrite c.tapeB c.headB (c.tapeB c.headB),c.headA+0,c.headB+0⟩:Configuration 21 a b)=_
  simp only [echo,Int.add_zero]


end TwoTapes.Physical.Preparation
