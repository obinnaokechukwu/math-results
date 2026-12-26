module
public import WindowTexOriginalActualMovingReturnReadbackTable
public import WindowTexOriginalParentActuallyReauthorsReturnedSlot
public import WindowTexOriginalActualMovingFreshCapAfterRepaint
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual moving code2 return: reauthor the entire owned slot
using the parent's protected B ruler, then freshly clear and
author its 4m+1 stage cap. Nothing is inferred from descendant
scratch. Original permanent A and all parent B are preserved,
and the two exact measured invoices are both charged. -/
theorem texOriginalActualMovingRepaintAndCap {K p a b : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (loB hiB : Fin b → Bool)
    (c : Configuration 3 (TexActualSuccessShiftA p a) b) (entry : c.state=0)
    (Bc B0 : Int) (m : Nat) (mp : 0<m) (room : 8≤K)
    (atBc : c.headB=Bc) (alignment : B0+Int.ofNat (m-1)=Bc-2)
    (ruler : ∀ i<m,let w:=c.tapeB (B0+Int.ofNat i); loB w=decide (i=0) ∧ hiB w=decide (i+1=m))
    (ownsA ownsB writesA : Int → Prop)
    (leaseA : ∀ i<K*m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (B0+Int.ofNat i)) (cross : ∀ i≤2,ownsB (Bc-Int.ofNat i)) :
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    let short:=texActualDetectorFixedShortRead hp ha hA
    let slotLow:=fun w=>rulerLowBit (unitRulerBits (nav w))
    let repaint:=texOriginalActualMovingRepaintTable (K:=K) h0 hN hw ha hA hp loB hiB
    let cap:=texOriginalActualMovingFreshCapTable loB hiB slotLow
    let T:=phaseSpliceTable repaint cap (phaseSpliceNewMode (3+(K+11)) (2:Fin 3)) (0:Fin 16)
    let repaintPaid:=2+((K*m+(K*m+(if K%2=0 then 1 else m)))+(m+(m+m)))+2
    let capPaid:=2+(4*m+2)+(4*m+1+2)
    let paid:=repaintPaid+capPaid
    let R:=run T (phaseSpliceOldCfg 16 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg (K+11) c)))
    let y:=R paid
    let stop:=phaseSpliceNewMode (3+(K+11)+3) (phaseSpliceNewMode 11 (phaseSpliceNewMode 2 (2:Fin 3)))
    (∀ t<paid,(R t).state≠stop) ∧ y.state=stop ∧ y.headA=c.headA ∧ y.headB=Bc ∧ y.tapeB=c.tapeB ∧
    (∀ i<K*m,let w:=y.tapeA (c.headA+Int.ofNat i);
      slotLow w=decide (i=0) ∧ rulerHighBit (unitRulerBits (nav w))=decide (i+1=K*m) ∧
      texSelectedAllocatorRawOrigin h0 (nav w)=false ∧
      rulerLowBit (short w)=decide (i=0) ∧ rulerHighBit (short w)=decide (i+1=m)) ∧
    (∀ i≤4*m,texEpochSlotOneWindowCap (y.tapeA (c.headA+Int.ofNat i))=decide (i=4*m)) ∧
    (∀ z,consumedPackedKeepB h0 (nav (y.tapeA z))=consumedPackedKeepB h0 (nav (c.tapeA z))) ∧
    (∀ z,(∀ i<K*m,z≠c.headA+Int.ofNat i)→y.tapeA z=c.tapeA z) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧ paid≤(2*K+23)*m := by
  intro nav short slotLow repaint cap T repaintPaid capPaid paid R y stop
  obtain ⟨reEarly,reState,reA,reB,reTape,reVisits,reFlags,reKeep,reOff,reBill⟩ :=
    texOriginalParentActuallyReauthorsReturnedSlot (K:=K) h0 hN hw ha hA hp false loB hiB c entry Bc B0 m
      (by omega) mp atBc alignment ruler ownsA ownsB writesA leaseA leaseB cross
  let seedRepaint:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg (K+11) c)
  let reStop:=run repaint seedRepaint repaintPaid
  have reMeasured : TexOriginalMeasuredWriteBank repaint seedRepaint repaintPaid reStop ownsA ownsB := by
    refine ⟨?_,rfl,reVisits⟩
    rw [show reStop.state=phaseSpliceNewMode (3+(K+11)) (2:Fin 3) from reState]
    exact reEarly
  let x:=phaseSpliceView (0:Fin 3) reStop
  have widthPos : 4*m<K*m := by
    have le : 8*m≤K*m := Nat.mul_le_mul_right m room
    omega
  have factors (u w : Fin (TexActualSuccessShiftA p a))
      (same : stationarySlotOld (by decide : 0<2) u=stationarySlotOld (by decide : 0<2) w) : slotLow u=slotLow w := by
    unfold slotLow nav texActualMovingStageNavReadMaterial
    rw [same]
  have capSlot (i : Nat) (hi : i≤4*m) : slotLow (x.tapeA (x.headA+Int.ofNat i))=decide (i=0) := by
    rw [show x.headA=c.headA from reA]
    exact (reFlags i (by omega)).1
  have slotLease (i : Nat) (hi : i≤4*m) : ownsA (x.headA+Int.ofNat i) ∧ writesA (x.headA+Int.ofNat i) := by
    rw [show x.headA=c.headA from reA]
    exact leaseA i (by omega)
  have nowRuler (i : Nat) (hi : i<m) : let w:=x.tapeB (B0+Int.ofNat i);
      loB w=decide (i=0) ∧ hiB w=decide (i+1=m) := by
    rw [show x.tapeB=c.tapeB from reTape]; exact ruler i hi
  obtain ⟨capEarly,capState,capA,capB,capTape,capMarks,capOld,capOff,capVisits⟩ :=
    texOriginalActualMovingFreshCapAfterRepaint loB hiB slotLow factors x rfl Bc B0 m mp reB alignment nowRuler
      capSlot ownsA ownsB writesA slotLease leaseB cross
  let capStop:=run cap (phaseSpliceOldCfg 5 (phaseSpliceOldCfg 8 x)) capPaid
  have capMeasured : TexOriginalMeasuredWriteBank cap (phaseSpliceView (0:Fin 16) reStop) capPaid capStop ownsA ownsB := by
    refine ⟨?_,rfl,capVisits⟩
    rw [show capStop.state=phaseSpliceNewMode 11 (phaseSpliceNewMode 2 (2:Fin 3)) from capState]
    exact capEarly
  have joined:=texOriginalMeasuredWriteBankAppend repaint cap seedRepaint reStop (0:Fin 16) capStop repaintPaid capPaid
    (by dsimp [capPaid]; omega) ownsA ownsB reMeasured capMeasured
  rw [show reStop.state=phaseSpliceNewMode (3+(K+11)) (2:Fin 3) from reState] at joined
  have reached : y=phaseSpliceNewCfg (3+(K+11)+3) capStop := joined.atStop
  have navHeld (z : Int) : nav (capStop.tapeA z)=nav (x.tapeA z) := by
    unfold nav texActualMovingStageNavReadMaterial
    have oldEq : stationarySlotOld (by decide : 0<2) (capStop.tapeA z)=stationarySlotOld (by decide : 0<2) (x.tapeA z) := capOld z
    rw [oldEq]
  have shortHeld (z : Int) : short (capStop.tapeA z)=short (x.tapeA z) := by
    unfold short texActualDetectorFixedShortRead
    have oldEq : stationarySlotOld (by decide : 0<2) (capStop.tapeA z)=stationarySlotOld (by decide : 0<2) (x.tapeA z) := capOld z
    rw [oldEq]
  have modeY : (phaseSpliceNewCfg (3+(K+11)+3) capStop).state=stop := congrArg (phaseSpliceNewMode (3+(K+11)+3)) capState
  have first : ∀ t<paid,(R t).state≠stop := by
    intro t ht
    have h := joined.first t ht
    rw [modeY] at h
    exact h
  refine ⟨first,?_,?_,?_,?_,?_,?_,?_,?_,joined.visits,?_⟩
  · rw [reached]; exact congrArg (phaseSpliceNewMode (3+(K+11)+3)) capState
  · rw [reached]; exact capA.trans reA
  · rw [reached]; exact capB
  · rw [reached]; exact capTape.trans reTape
  · intro i hi; rw [reached]
    change (let w:=capStop.tapeA (c.headA+Int.ofNat i);
      slotLow w=decide (i=0) ∧ rulerHighBit (unitRulerBits (nav w))=decide (i+1=K*m) ∧
      texSelectedAllocatorRawOrigin h0 (nav w)=false ∧
      rulerLowBit (short w)=decide (i=0) ∧ rulerHighBit (short w)=decide (i+1=m))
    dsimp [slotLow]
    rw [navHeld,shortHeld]
    have flags : let w:=x.tapeA (c.headA+Int.ofNat i);
        slotLow w=decide (i=0) ∧ rulerHighBit (unitRulerBits (nav w))=decide (i+1=K*m) ∧
        texSelectedAllocatorRawOrigin h0 (nav w)=(false && decide (i=0)) ∧
        rulerLowBit (short w)=decide (i=0) ∧ rulerHighBit (short w)=decide (i+1=m) := reFlags i hi
    exact ⟨flags.1,flags.2.1,flags.2.2.1.trans (by rfl),flags.2.2.2.1,flags.2.2.2.2⟩
  · intro i hi; rw [reached]
    change texEpochSlotOneWindowCap (capStop.tapeA (c.headA+Int.ofNat i))=_
    rw [←reA]
    exact capMarks i hi
  · intro z; rw [reached]
    change consumedPackedKeepB h0 (nav (capStop.tapeA z))=consumedPackedKeepB h0 (nav (c.tapeA z))
    rw [navHeld]
    exact reKeep z
  · intro z away; rw [reached]
    have eq : capStop.tapeA z=x.tapeA z := by
      by_contra ne
      obtain ⟨i,hi,pose⟩:=capOff z ne
      exact away i (by omega) (pose.trans (congrArg (fun w=>w+Int.ofNat i) reA))
    exact eq.trans (reOff z away)
  · have bill : repaintPaid≤(2*K+8)*m := reBill
    have capBill : capPaid≤15*m := by dsimp [capPaid]; omega
    rw [show (2*K+23)*m=(2*K+8)*m+15*m by rw [←Nat.add_mul]]
    dsimp [paid]; omega

end TwoTapes.Physical.Preparation
