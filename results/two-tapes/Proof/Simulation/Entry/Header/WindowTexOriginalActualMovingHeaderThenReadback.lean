module
public import WindowTexActualMovingHeaderReadbackLocalFieldsMaterial
public import WindowTexActualMovingHeaderReadbackLocalClockMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texOriginalActualMovingHeaderThenReadback {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (c : Configuration 3 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) (entry : c.state=0)
    (Bc : Int) (e m : Nat) (atBc : c.headB=Bc)
    (header : let H:=texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
      (∀ i<e,let w:=c.tapeB (Bc+Int.ofNat i);
        H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e)) ∧
      (e=0 → H.token (c.tapeB Bc)=false))
    (cap : ∀ i≤4*m,stationarySlotPayload (by decide : 0<2) (c.tapeA (c.headA+Int.ofNat i))=
      (if i=4*m then (1:Fin 2) else 0))
    (ownsA ownsB writesA writesB : Int → Prop) (park : ownsA c.headA)
    (headerLease : ∀ i≤e,ownsB (Bc+Int.ofNat i)) (headerGrant : ∀ i<max e 1,writesB (Bc+Int.ofNat i))
    (leaseA : ∀ i≤4*m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤4*m,ownsB (Bc+Int.ofNat e+Int.ofNat i))
    (recordGrant : ∀ i≤4*m,writesB (Bc+Int.ofNat e+Int.ofNat i)) :
    let _head:=texActualMovingReinstallHeaderBranchTableMaterial (a:=TexActualSuccessShiftA p a) hd hr D hg
    let T:=texActualMovingReadbackAfterHeaderTableMaterial (a:=a) hp hd hh hr hg D
    let d:=max e 1
    let n:=4*m+1
    let paid:=d+n
    let R:=run T (phaseSpliceOldCfg 2 c)
    let y:=R paid
    (∀ t<paid,(R t).state≠phaseSpliceNewMode 3 (1:Fin 2)) ∧ y.state=phaseSpliceNewMode 3 (1:Fin 2) ∧
    y.headA=c.headA+Int.ofNat (4*m) ∧ y.headB=Bc+Int.ofNat e+Int.ofNat (4*m) ∧
    (∀ i≤4*m,∀ j,texEpochIncomingSlotDatum hp E (y.tapeA (c.headA+Int.ofNat i)) j=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (Bc+Int.ofNat e+Int.ofNat i))) j) ∧
    (∀ z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ z,(∀ i≤4*m,z≠c.headA+Int.ofNat i) → y.tapeA z=c.tapeA z) ∧
    (∀ z,z<Bc → y.tapeB z=c.tapeB z) ∧
    (∀ z,Bc≤z → z≤Bc+Int.ofNat e+Int.ofNat (4*m)→∀ j,texEpochLaneGuideRead D hg (y.tapeB z) j=false) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,texActualMovingHeaderLetterMaterial hd hr hg (y.tapeB z)=texActualMovingHeaderLetterMaterial hd hr hg (c.tapeB z)) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ i<n,writesB (R (d+i)).headB) := by
  intro head T d n paid R y
  obtain ⟨early,reached,visits,grant⟩ := texActualMovingHeaderReadbackLocalClockMaterial hp hd hh hr hg D E c entry Bc e m
    atBc header cap ownsA ownsB writesA writesB park headerLease headerGrant leaseA leaseB recordGrant
  obtain ⟨mode,atA,atB,data,keep,off,parent,guide,left,letters⟩ :=
    texActualMovingHeaderReadbackLocalFieldsMaterial hp hd hh hr hg D E c entry Bc e m
      atBc header cap ownsA ownsB writesA writesB park headerLease headerGrant leaseA leaseB
  have endpoint : y=phaseSpliceNewCfg 3 (run (texActualMovingReturnedReadbackTableMaterial (a:=a) hp hd hh hr hg D)
      (phaseSpliceView (0:Fin 2) (run head c d)) n) := reached
  refine ⟨early,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,visits,grant⟩
  · rw [endpoint]; exact congrArg (phaseSpliceNewMode 3) mode
  · rw [endpoint]; exact atA
  · rw [endpoint]; exact atB
  · rw [endpoint]; exact data
  · rw [endpoint]; exact keep
  · rw [endpoint]; exact off
  · rw [endpoint]; exact parent
  · rw [endpoint]; exact guide
  · rw [endpoint]; exact left
  · rw [endpoint]; exact letters

end TwoTapes.Physical.Preparation
