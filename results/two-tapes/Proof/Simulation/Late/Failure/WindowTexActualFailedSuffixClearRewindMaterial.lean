module
public import WindowTexOriginalFailedSuffixCounterClearMeasured
public import WindowTexOriginalWritebackActualBothHomes
public import WindowTexOriginalMeasuredWriteBankAppend
public import WindowTexOriginalOwnedSlotCounterRippleValue
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Newly selected actual four-mode failure-only counter clear and
read-only B-low rewind. The two measured constituent tables are explicit;
no historical unavailable rewind identity is assumed. -/
def texActualFailedSuffixClearRewindTableMaterial {a b raw:Nat} (F:TexSlotCounterLens b raw) : Table 4 a b :=
  phaseSpliceTable (texOriginalFailedSuffixCounterClearOutTable F)
    (texOriginalWritebackParkedBLeftTable F.lo) (1:Fin 2) (0:Fin 2)

theorem texActualFailedSuffixAllZeroCounterMaterial (u:Nat) (digits:Nat→Bool)
    (zero:∀ i<u,digits i=false) : texSlotCounterValue u digits=0 := by
  induction u generalizing digits with
  | zero => rfl
  | succ u ih =>
    have head:=zero 0 (Nat.zero_lt_succ _)
    have tail:=ih (fun i=>digits (i+1)) (fun i hi=>zero (i+1) (Nat.succ_lt_succ hi))
    simp only [texSlotCounterValue,head,tail,Bool.false_eq_true,ite_false,Nat.mul_zero,Nat.add_zero]

/-- Actual returned stationary A1/arithmetic-low clear, every real
digit written to zero, then actual first B-low arrival. No future
counter value or new head pose is supplied. Exactly 2u paid ticks. -/
theorem texActualFailedSuffixClearRewindMeasuredMaterial {a b raw:Nat}
    (F:TexSlotCounterLens b raw) (c:Configuration 2 a b) (entry:c.state=0)
    (u:Nat) (up:0<u)
    (chart:∀ i<u,let w:=c.tapeB (c.headB+Int.ofNat i);
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (ownsA ownsB writeB:Int→Prop) (park:ownsA c.headA)
    (lease:∀ i<u,ownsB (c.headB+Int.ofNat i) ∧ writeB (c.headB+Int.ofNat i)) :
    let _clear:=texOriginalFailedSuffixCounterClearOutTable (a:=a) F
    let _rewind:=texOriginalWritebackParkedBLeftTable (a:=a) F.lo
    let T:=texActualFailedSuffixClearRewindTableMaterial (a:=a) F
    let R:=run T (phaseSpliceOldCfg 2 c)
    let paid:=u+u
    let y:=R paid
    (∀ t<paid,(R t).state≠phaseSpliceNewMode 2 (1:Fin 2)) ∧
    y.state=phaseSpliceNewMode 2 (1:Fin 2) ∧ y.headA=c.headA ∧ y.headB=c.headB ∧ y.tapeA=c.tapeA ∧
    (∀ z,F.oldWord (y.tapeB z)=F.oldWord (c.tapeB z) ∧ F.lo (y.tapeB z)=F.lo (c.tapeB z) ∧ F.hi (y.tapeB z)=F.hi (c.tapeB z)) ∧
    (∀ z,(∀ i<u,z≠c.headB+Int.ofNat i)→y.tapeB z=c.tapeB z) ∧
    texSlotCounterValue u (fun i=>F.digit (y.tapeB (c.headB+Int.ofNat i)))=0 ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro clear rewind T R paid y
  have frames:=texOriginalFailedSuffixCounterClearOutMeasured F c entry u up chart ownsA ownsB writeB park lease
  let x:=run clear c u
  obtain ⟨mode,aHeld,bHead,aTape,words,_,_,held⟩:=frames u le_rfl
  have hit:x.state=1 := mode.trans (ite_eq_left rfl)
  have high:x.headB=c.headB+Int.ofNat (u-1) := bHead.trans (congrArg (fun i=>c.headB+Int.ofNat i) (Nat.min_eq_right (by omega)))
  have first:TexOriginalMeasuredWriteBank clear c u x ownsA ownsB := by
    refine ⟨?_,rfl,?_⟩
    · intro t ht
      rw [hit,(frames t ht.le).1,ite_eq_right (Nat.ne_of_lt ht)]
      decide
    · intro t ht
      exact ⟨(frames t ht).2.2.2.2.2.1,(frames t ht).2.2.2.2.2.2.1⟩
  let z:=phaseSpliceView (0:Fin 2) x
  have zHead:z.headB=c.headB+Int.ofNat (u-1) := high
  have zA:z.headA=c.headA := aHeld
  have pos:(0:Int)≤Int.ofNat (u-1) := Int.ofNat_le.mpr (Nat.zero_le _)
  have lower:c.headB≤z.headB := by rw [zHead]; omega
  have index (v:Int) (lo:c.headB≤v) (hi:v≤z.headB) :
      ∃ i<u,v=c.headB+Int.ofNat i := by
    let i:=(v-c.headB).toNat
    have cast:Int.ofNat i=v-c.headB := Int.toNat_of_nonneg (by omega)
    have lim:Int.ofNat i≤Int.ofNat (u-1) := by rw [cast]; omega
    have ib:i≤u-1 := Int.ofNat_le.mp lim
    exact ⟨i,by omega,by omega⟩
  have lowChart (v:Int) (lo:c.headB≤v) (hi:v≤z.headB) :
      F.lo (z.tapeB v)=decide (v=c.headB) := by
    obtain ⟨i,ib,pose⟩:=index v lo hi
    change F.lo (x.tapeB v)=_
    rw [(held v).2.1,pose,(chart i ib).1]
    apply decide_eq_decide.mpr
    constructor
    · intro eq
      rw [eq]; exact Int.add_zero _
    · intro eq
      have same:c.headB+Int.ofNat i=c.headB+Int.ofNat 0 := eq.trans (Int.add_zero _).symm
      exact Int.ofNat_inj.mp (Int.add_left_cancel same)
  have corridor (v:Int) (lo:c.headB≤v) (hi:v≤z.headB) : ownsB v := by
    obtain ⟨i,ib,pose⟩:=index v lo hi
    rw [pose]
    exact (lease i ib).1
  have back:=texOriginalWritebackActualParkedBHome F.lo z rfl c.headB z.headB lower le_rfl lowChart ownsA ownsB
    (zA.symm ▸ park) corridor
  have clock:(z.headB-c.headB).toNat+1=u := by
    have len:z.headB-c.headB=Int.ofNat (u-1) := by rw [zHead]; omega
    rw [len,show (Int.ofNat (u-1)).toNat=u-1 from Int.toNat_natCast _]
    omega
  rw [clock] at back
  let finish:Configuration 2 a b:=⟨1,x.tapeA,x.tapeB,c.headA,c.headB⟩
  have second:TexOriginalMeasuredWriteBank rewind z u finish ownsA ownsB := by
    refine ⟨back.1,?_,back.2.2⟩
    exact back.2.1.trans (by rw [zA]; rfl)
  have joined:=texOriginalMeasuredWriteBankAppend clear rewind c x (0:Fin 2) finish u u up
    ownsA ownsB first second
  rw [hit] at joined
  have endEq:y=phaseSpliceNewCfg 2 finish := joined.atStop
  refine ⟨joined.first,?_,?_,?_,?_,?_,?_,?_,joined.visits⟩
  · rw [endEq]; rfl
  · rw [endEq]; rfl
  · rw [endEq]; rfl
  · rw [endEq]; exact aTape
  · intro v; rw [endEq]; exact held v
  · intro v away
    rw [endEq]
    change x.tapeB v=c.tapeB v
    rw [words v,ite_eq_right]
    rintro ⟨i,ib,pose⟩
    exact away i ib pose
  · apply texActualFailedSuffixAllZeroCounterMaterial
    intro i ib
    rw [endEq]
    change F.digit (x.tapeB (c.headB+Int.ofNat i))=false
    rw [words (c.headB+Int.ofNat i),ite_eq_left ⟨i,ib,rfl⟩]
    exact F.digitPut _ _

end TwoTapes.Physical.Preparation
