module
public import WindowTexOriginalDirectActuallyClearsAndAuthorsRecordHigh
public import WindowTexOriginalLateDirectActuallyReachesParentShortHigh
public import WindowTexActualSuccessShiftPrimitiveRows
public import WindowTexActualSuccessShiftCapPairMaterial
public import WindowTexOriginalMeasuredWriteBankAppend
public import WindowTexOriginalWritebackActualBothHomes
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual independent compact stage cap writer, which keeps the
entire original inner A word. The previous descendant can have
overwritten every old cap; no old stop chart is used. -/
def texOriginalMovingCapPut {a : Nat} (mark : Bool) (w : Fin (2*a)) : Fin (2*a) :=
  stationarySlotWord (if mark then (1:Fin 2) else 0) (stationarySlotOld (by decide : 0<2) w)

theorem texOriginalMovingCapPutFields {p a : Nat} (mark : Bool) (w : Fin (TexActualSuccessShiftA p a)) :
    let y:=texOriginalMovingCapPut mark w
    texEpochSlotOneWindowCap y=mark ∧ stationarySlotOld (by decide : 0<2) y=stationarySlotOld (by decide : 0<2) w := by
  intro y
  refine ⟨?_,stationarySlotOld_word (by decide) _ _⟩
  unfold y texOriginalMovingCapPut texEpochSlotOneWindowCap
  rw [stationarySlotPayload_word]
  cases mark <;> decide

/-- From the actual parent repaint's reached Aj,Bc, use the
protected B short ruler to freshly author all 4m+1 stage
endpoint bits. Rewind A on its newly authored nav low then
cross two actual B echo rows back to Bc. Only the independent
cap bit in the active slot is written. -/
theorem texOriginalActualMovingFreshCapAfterRepaint {p a b : Nat}
    (loB hiB : Fin b → Bool) (slotLow : Fin (TexActualSuccessShiftA p a) → Bool)
    (slotFactor : ∀ x y,stationarySlotOld (by decide : 0<2) x=stationarySlotOld (by decide : 0<2) y → slotLow x=slotLow y)
    (c : Configuration 3 (TexActualSuccessShiftA p a) b) (entry : c.state=0)
    (Bc B0 : Int) (m : Nat) (mp : 0<m) (atBc : c.headB=Bc)
    (alignment : B0+Int.ofNat (m-1)=Bc-2)
    (ruler : ∀ i<m,let w:=c.tapeB (B0+Int.ofNat i);
      loB w=decide (i=0) ∧ hiB w=decide (i+1=m))
    (slot : ∀ i≤4*m,slotLow (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (ownsA ownsB writesA : Int → Prop)
    (leaseA : ∀ i≤4*m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (B0+Int.ofNat i)) (cross : ∀ i≤2,ownsB (Bc-Int.ofNat i)) :
    let retreat:=texOriginalLateDirectTwoPaidBackToShortHigh (a:=TexActualSuccessShiftA p a) (b:=b)
    let nav:=texSlotKNavTable 4 (fun w _ _=>texOriginalMovingCapPut false w) loB hiB
    let finish:=texOriginalDirectFinishFreshRecordHigh (b:=b) (texOriginalMovingCapPut true)
    let author:=phaseSpliceTable nav finish (4:Fin 5) (0:Fin 3)
    let first:=phaseSpliceTable retreat author (2:Fin 3) (phaseSpliceOldMode 3 (0:Fin 5))
    let rewind:=texOriginalWritebackParkedALeftTable (b:=b) slotLow
    let enter:=texParentTwoStepBIngress (a:=TexActualSuccessShiftA p a) (b:=b)
    let back:=phaseSpliceTable rewind enter (1:Fin 2) (0:Fin 3)
    let T:=phaseSpliceTable first back (phaseSpliceNewMode 3 (phaseSpliceNewMode 5 (2:Fin 3))) (0:Fin 5)
    let R:=run T (phaseSpliceOldCfg 5 (phaseSpliceOldCfg 8 c))
    let paid:=2+(4*m+2)+(4*m+1+2)
    let y:=R paid
    (∀ t<paid,(R t).state≠phaseSpliceNewMode 11 (phaseSpliceNewMode 2 (2:Fin 3))) ∧
    y.state=phaseSpliceNewMode 11 (phaseSpliceNewMode 2 (2:Fin 3)) ∧
    y.headA=c.headA ∧ y.headB=Bc ∧ y.tapeB=c.tapeB ∧
    (∀ i≤4*m,texEpochSlotOneWindowCap (y.tapeA (c.headA+Int.ofNat i))=decide (i=4*m)) ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (y.tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,y.tapeA z≠c.tapeA z→∃ i≤4*m,z=c.headA+Int.ofNat i) ∧
    ∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro retreat nav finish author first rewind enter back T R paid y
  have park : ownsA c.headA := by simpa using (leaseA 0 (Nat.zero_le _)).1
  have retreatRun := texOriginalLateDirectActuallyReachesParentShortHigh c entry Bc atBc ownsA ownsB park cross
  let r : Configuration 3 (TexActualSuccessShiftA p a) b :=⟨2,c.tapeA,c.tapeB,c.headA,Bc-2⟩
  have retreatMeasured : TexOriginalMeasuredWriteBank retreat c 2 r ownsA ownsB :=
    ⟨retreatRun.1,retreatRun.2.1,retreatRun.2.2⟩
  let x:=phaseSpliceView (0:Fin 5) r
  let ownsSlot:=fun z : Int=>∃ i≤4*m,z=c.headA+Int.ofNat i
  have anchor : x.headB=texSlotKNavAnchor B0 m 0 := alignment.symm
  have leases (i : Nat) (hi : i≤4*m) : ownsA (x.headA+Int.ofNat i) ∧ ownsSlot (x.headA+Int.ofNat i) :=
    ⟨(leaseA i hi).1,i,hi,rfl⟩
  obtain ⟨authorEarly,authorState,authorA,authorB,authorTape,authorMarks,authorOld,authorExterior,authorVisits⟩ :=
    texOriginalDirectActuallyClearsAndAuthorsRecordHigh (texOriginalMovingCapPut false) (texOriginalMovingCapPut true)
      texEpochSlotOneWindowCap (stationarySlotOld (by decide : 0<2))
      (fun w=>(texOriginalMovingCapPutFields false w).1) (fun w=>(texOriginalMovingCapPutFields true w).1)
      (fun w=>(texOriginalMovingCapPutFields false w).2) (fun w=>(texOriginalMovingCapPutFields true w).2)
      loB hiB x B0 m mp rfl anchor ruler ownsA ownsB ownsSlot leases leaseB
  let authorStop:=run author (phaseSpliceOldCfg 3 x) (4*m+2)
  have authorMeasured : TexOriginalMeasuredWriteBank author (phaseSpliceView (phaseSpliceOldMode 3 (0:Fin 5)) r)
      (4*m+2) authorStop ownsA ownsB := by
    refine ⟨?_,rfl,authorVisits⟩
    rw [show authorStop.state=phaseSpliceNewMode 5 (2:Fin 3) from authorState]
    exact authorEarly
  have firstRun:=texOriginalMeasuredWriteBankAppend retreat author c r (phaseSpliceOldMode 3 (0:Fin 5))
    authorStop 2 (4*m+2) (by omega) ownsA ownsB retreatMeasured authorMeasured
  have authorAtB : authorStop.headB=Bc-2 := authorB.trans alignment
  let z:=phaseSpliceView (0:Fin 2) authorStop
  let d:=4*m+1
  have addresses (i : Nat) (hi : i<d) : signedRulerAddress z.headA .left i=c.headA+Int.ofNat (4*m-i) := by
    rw [show z.headA=authorStop.headA from rfl,authorA]
    simp only [signedRulerAddress,Motion.delta,Int.neg_mul,Int.one_mul]
    have bound:i≤4*m:=by dsimp [d] at hi; omega
    have sum:Int.ofNat (4*m-i)+Int.ofNat i=Int.ofNat (4*m):=
      (Int.ofNat_add_ofNat (4*m-i) i).trans (congrArg Int.ofNat (Nat.sub_add_cancel bound))
    change c.headA+Int.ofNat (4*m)-Int.ofNat i=c.headA+Int.ofNat (4*m-i)
    omega
  have marks (i : Nat) (hi : i<d) : slotLow (z.tapeA (signedRulerAddress z.headA .left i))=decide (i+1=d) := by
    rw [addresses i hi]
    exact (slotFactor _ _ (authorOld _)).trans ((slot _ (Nat.sub_le _ _)).trans (decide_eq_decide.mpr (by dsimp [d]; omega)))
  have rewindRun := texOriginalActualStageASeek slotLow .left z rfl d (Nat.succ_pos _) marks
    ownsA ownsB (by change ownsB authorStop.headB; rw [authorAtB]; simpa using cross 2 le_rfl)
    (fun i hi=>by rw [addresses i hi]; exact (leaseA _ (Nat.sub_le _ _)).1)
  have home : signedRulerAddress z.headA .left (d-1)=c.headA := by rw [addresses _ (by dsimp [d]; omega)]; simp [d]
  rw [home] at rewindRun
  let w : Configuration 3 (TexActualSuccessShiftA p a) b :=⟨0,z.tapeA,z.tapeB,c.headA,Bc-2⟩
  have crossNow (i : Nat) (hi : i≤2) : ownsB (Bc-2+Int.ofNat i) := by
    have pose : Bc-2+Int.ofNat i=Bc-Int.ofNat (2-i) := by
      have sum:Int.ofNat (2-i)+Int.ofNat i=2:=
        (Int.ofNat_add_ofNat (2-i) i).trans (congrArg Int.ofNat (Nat.sub_add_cancel hi))
      omega
    rw [pose]; exact cross _ (by omega)
  obtain ⟨actualEnter,enterEarly,enterState,_⟩ := texParentTwoStepBIngressMeasured w Bc rfl rfl ownsA ownsB park crossNow
  have second : ReadOnlyBankRun enter w 2 2 c.headA Bc ownsA ownsB := by
    refine ⟨enterEarly,?_,?_⟩
    · have h:=(actualEnter 2 le_rfl).1
      rw [h]; simp [w]
    · intro t ht; exact (actualEnter t ht).2
  rw [show z.headB=Bc-2 from authorAtB] at rewindRun
  have rewindEq : rewind=signedRulerDriveTable (b:=b) slotLow .left .stay false := by
    funext q sx sy
    unfold rewind texOriginalWritebackParkedALeftTable nestedExchangeTable texOriginalWritebackParkedBLeftTable signedRulerDriveTable
    by_cases active:q=0
    · simp only [active,ite_true]
      cases slotLow sx <;> rfl
    · simp only [active,ite_false]
  rw [←rewindEq] at rewindRun
  have backRun := readOnlyBankAppend rewind enter z d 2 (1:Fin 2) (0:Fin 3) (2:Fin 3) c.headA (Bc-2)
    c.headA Bc ownsA ownsB rewindRun second (by decide)
  let out : Configuration 5 (TexActualSuccessShiftA p a) b :=
    ⟨phaseSpliceNewMode 2 (2:Fin 3),authorStop.tapeA,authorStop.tapeB,c.headA,Bc⟩
  have backMeasured : TexOriginalMeasuredWriteBank back (phaseSpliceView (0:Fin 5) (phaseSpliceNewCfg 3 authorStop))
    (d+2) out ownsA ownsB := ⟨backRun.1,backRun.2.1,backRun.2.2⟩
  have joined:=texOriginalMeasuredWriteBankAppend first back (phaseSpliceOldCfg 8 c) (phaseSpliceNewCfg 3 authorStop)
    (0:Fin 5) out (2+(4*m+2)) (d+2) (by dsimp [d]; omega) ownsA ownsB firstRun backMeasured
  rw [show (phaseSpliceNewCfg 3 authorStop).state=phaseSpliceNewMode 3 (phaseSpliceNewMode 5 (2:Fin 3)) from
    congrArg (phaseSpliceNewMode 3) authorState] at joined
  have reached : y=phaseSpliceNewCfg 11 out := joined.atStop
  refine ⟨joined.first,?_,?_,?_,?_,?_,?_,?_,joined.visits⟩
  · rw [reached]; rfl
  · rw [reached]; rfl
  · rw [reached]; rfl
  · rw [reached]; exact authorTape
  · intro i hi; rw [reached]; exact authorMarks i hi
  · intro z0; rw [reached]; exact authorOld z0
  · intro z0 h; rw [reached] at h; exact authorExterior z0 h

end TwoTapes.Physical.Preparation
