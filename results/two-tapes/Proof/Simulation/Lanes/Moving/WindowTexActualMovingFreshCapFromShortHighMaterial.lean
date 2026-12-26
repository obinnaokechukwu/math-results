module
public import WindowTexActualSuccessShiftCapPairMaterial
public import WindowTexOriginalDirectActuallyClearsAndAuthorsRecordHigh
public import WindowTexActualSuccessShiftPrimitiveRows
public import WindowTexOriginalWritebackActualBothHomes
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Fresh next active slot cap, from true B short high and
actual A next-low. The allocator supplied no earlier compact
record end. The actual four short strokes clear the complete
prefix and one final paid stamp authors 4m, then true A-home
rewind. Entire underlying A raw word and B tape are held. -/
theorem texActualMovingFreshCapFromShortHighMaterial {p a b : Nat}
    (loB hiB : Fin b → Bool) (slotLow : Fin (TexActualSuccessShiftA p a) → Bool)
    (slotFactor : ∀ x y,stationarySlotOld (by decide : 0<2) x=stationarySlotOld (by decide : 0<2) y → slotLow x=slotLow y)
    (c : Configuration 5 (TexActualSuccessShiftA p a) b) (entry : c.state=0)
    (Bc B0 : Int) (m : Nat) (mp : 0<m) (atHigh : c.headB=Bc-2)
    (alignment : B0+Int.ofNat (m-1)=Bc-2)
    (ruler : ∀ i<m,let w:=c.tapeB (B0+Int.ofNat i); loB w=decide (i=0)∧hiB w=decide (i+1=m))
    (slot : ∀ i≤4*m,slotLow (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (ownsA ownsB writesA : Int → Prop)
    (leaseA : ∀ i≤4*m,ownsA (c.headA+Int.ofNat i)∧writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (B0+Int.ofNat i)) :
    let nav:=texSlotKNavTable 4 (fun w _ _=>texEpochSlotOneWindowCapPut w false) loB hiB
    let finish:=texOriginalDirectFinishFreshRecordHigh (b:=b) (fun w=>texEpochSlotOneWindowCapPut w true)
    let author:=phaseSpliceTable nav finish (4:Fin 5) (0:Fin 3)
    let rewind:=texOriginalWritebackParkedALeftTable (b:=b) slotLow
    let T:=phaseSpliceTable author rewind (7:Fin 8) (0:Fin 2)
    let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 3 c)
    let paid:=(4*m+2)+(4*m+1)
    let R:=run T seed
    let y:=R paid
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB ∧ y.state=9 ∧
    y.headA=c.headA ∧ y.headB=Bc-2 ∧ y.tapeB=c.tapeB ∧
    (∀ i≤4*m,texEpochSlotOneWindowCap (y.tapeA (c.headA+Int.ofNat i))=decide (i=4*m)) ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (y.tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,y.tapeA z≠c.tapeA z → ∃ i≤4*m,z=c.headA+Int.ofNat i) := by
  intro nav finish author rewind T seed paid R y
  let ownsSlot:=fun z : Int=>∃ i≤4*m,z=c.headA+Int.ofNat i
  have anchor : c.headB=texSlotKNavAnchor B0 m 0:=atHigh.trans alignment.symm
  have leases(i : Nat)(hi:i≤4*m):ownsA (c.headA+Int.ofNat i)∧ownsSlot (c.headA+Int.ofNat i):=
    ⟨(leaseA i hi).1,i,hi,rfl⟩
  obtain ⟨early,mode,headA,headB,raw,marks,old,exterior,visits⟩:=
    texOriginalDirectActuallyClearsAndAuthorsRecordHigh (fun w=>texEpochSlotOneWindowCapPut w false) (fun w=>texEpochSlotOneWindowCapPut w true)
      texEpochSlotOneWindowCap (stationarySlotOld (by decide : 0<2))
      (fun w=>(texEpochSlotOneWindowCapPutFields w false).1) (fun w=>(texEpochSlotOneWindowCapPutFields w true).1)
      (fun w=>(texEpochSlotOneWindowCapPutFields w false).2) (fun w=>(texEpochSlotOneWindowCapPutFields w true).2)
      loB hiB c B0 m mp entry anchor ruler ownsA ownsB ownsSlot leases leaseB
  let stop:=run author (phaseSpliceOldCfg 3 c) (4*m+2)
  have measured : TexOriginalMeasuredWriteBank author (phaseSpliceOldCfg 3 c) (4*m+2) stop ownsA ownsB :=
    ⟨by rw [mode]; exact early,rfl,visits⟩
  let x:=phaseSpliceView (0:Fin 2) stop
  let d:=4*m+1
  have atB:x.headB=Bc-2:=headB.trans alignment
  have addr(i : Nat)(hi:i<d):signedRulerAddress x.headA .left i=c.headA+Int.ofNat (4*m-i):=by
    rw [show x.headA=stop.headA from rfl,headA]
    simp only [signedRulerAddress,Motion.delta,Int.neg_mul,Int.one_mul]
    have bound : i≤4*m := by dsimp [d] at hi; omega
    have castSub : Int.ofNat (4*m-i)=Int.ofNat (4*m)-Int.ofNat i := Int.ofNat_sub bound
    rw [castSub]
    omega
  have seen(i : Nat)(hi:i<d):slotLow (x.tapeA (signedRulerAddress x.headA .left i))=decide (i+1=d):=by
    rw [addr i hi]
    exact (slotFactor _ _ (old _)).trans ((slot _ (Nat.sub_le _ _)).trans (decide_eq_decide.mpr (by dsimp [d]; omega)))
  have back:=texOriginalActualStageASeek slotLow .left x rfl d (Nat.succ_pos _) seen ownsA ownsB (visits _ le_rfl).2
    (fun i hi=>by rw [addr i hi]; exact (leaseA _ (Nat.sub_le _ _)).1)
  have home:signedRulerAddress x.headA .left (d-1)=c.headA:=by rw [addr _ (by dsimp [d]; omega)]; simp [d]
  rw [home,atB] at back
  have rewindEq : rewind=signedRulerDriveTable (b:=b) slotLow .left .stay false := by
    funext q sx sy
    unfold rewind texOriginalWritebackParkedALeftTable nestedExchangeTable texOriginalWritebackParkedBLeftTable signedRulerDriveTable
    by_cases active:q=0
    · simp only [active,ite_true]
      cases slotLow sx <;> rfl
    · simp only [active,ite_false]
  rw [←rewindEq] at back
  let out : Configuration 2 _ _:=⟨1,stop.tapeA,stop.tapeB,c.headA,Bc-2⟩
  have measuredBack : TexOriginalMeasuredWriteBank rewind x d out ownsA ownsB :=
    ⟨back.1,back.2.1,back.2.2⟩
  have joined:=texOriginalMeasuredWriteBankAppend author rewind (phaseSpliceOldCfg 3 c) stop (0:Fin 2) out (4*m+2) d
    (Nat.succ_pos _) ownsA ownsB measured measuredBack
  rw [mode] at joined
  have pose:y=phaseSpliceNewCfg 8 out:=joined.atStop
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pose]
    exact joined
  · rw [pose]
    rfl
  · rw [pose]
    rfl
  · rw [pose]
    rfl
  · rw [pose]; exact raw
  · intro i hi; rw [pose]; exact marks i hi
  · intro v; rw [pose]; exact old v
  · intro v ne; rw [pose] at ne; exact exterior v ne

end TwoTapes.Physical.Preparation
