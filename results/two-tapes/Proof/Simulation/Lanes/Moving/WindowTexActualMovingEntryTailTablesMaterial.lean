module
public import WindowTexActualMovingWholeChildPutMaterial
public import WindowTexOriginalActualRetainedReturnsToAuthoredEdge
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual child entry branch output, built by the measured
positive or true-zero tables. These fields are not an assumed
execution relation; the two concrete providers below install
all physical words and stop at the actual Bc. -/
structure TexOriginalMovingEntryTail {p a b k g r q : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r) (D : (Fin (k+1) → Bool)≃Fin r)
    (E : Fin p≃TexOriginalLogicalRecord k g)
    (T : Table q a (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (seed : Configuration q a (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (read : Fin a → Fin k → Fin g×Bool)
    (m : Nat) (Bc : Int) (paid : Nat) (stop : Fin q) (ownsA ownsB : Int → Prop) : Prop where
  first : ∀ t<paid,(run T seed t).state≠stop
  state : (run T seed paid).state=stop
  a : (run T seed paid).headA=seed.headA
  b : (run T seed paid).headB=Bc
  tapeA : (run T seed paid).tapeA=seed.tapeA
  columns : ∀ i≤4*m,∀ j,texSharedWindowLaneWord hp hd hh hr E
    (stationarySlotOld (texEpochRecordGuidePos hg) ((run T seed paid).tapeB (seed.headB+Int.ofNat i))) j=
      read (seed.tapeA (seed.headA+Int.ofNat i)) j
  recordLeft : ∀ i≤4*m,texEpochRecordLeftRead hg ((run T seed paid).tapeB (seed.headB+Int.ofNat i))=decide (i=0)
  guides : ∀ i≤4*m,∀ j,texEpochLaneGuideRead D hg ((run T seed paid).tapeB (seed.headB+Int.ofNat i)) j=false
  endMark : ∀ i≤4*m,stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
    (stationarySlotOld (texEpochRecordGuidePos hg) ((run T seed paid).tapeB (seed.headB+Int.ofNat i))))))=
      (if i=4*m then (1:Fin 2) else 0)
  raw : ∀ i≤4*m,let w:=stationarySlotOld (texEpochRecordGuidePos hg) ((run T seed paid).tapeB (seed.headB+Int.ofNat i));
    let old:=stationarySlotOld (texEpochRecordGuidePos hg) (seed.tapeB (seed.headB+Int.ofNat i));
    unitRulerBits w=unitRulerBits old ∧ unitRulerBits (unitRulerOld hr w)=unitRulerBits (unitRulerOld hr old) ∧
    unitRulerBits (unitRulerOld hh (unitRulerOld hr w))=unitRulerBits (unitRulerOld hh (unitRulerOld hr old))
  off : ∀ z,(∀ i≤4*m,z≠seed.headB+Int.ofNat i) → (run T seed paid).tapeB z=seed.tapeB z
  visits : ∀ t≤paid,ownsA (run T seed t).headA ∧ ownsB (run T seed t).headB

def texOriginalActualMovingEntryTailZeroTable {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (slotLow : Fin (TexActualSuccessShiftA p a) → Bool) :
    Table 6 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let copy:=texOriginalActualMovingWholeChildDepositTable hp hd hh hr hg D E slotLow
  let A:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) slotLow .left .stay false
  let B:=taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) (texEpochRecordLeftRead hg)
  let rewind:=phaseSpliceTable A B (1:Fin 2) (0:Fin 2)
  phaseSpliceTable copy rewind (1:Fin 2) (0:Fin 4)

def texOriginalActualMovingEntryTailPositiveTable {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (slotLow : Fin (TexActualSuccessShiftA p a) → Bool)
    (first : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) → Bool) :
    Table 10 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let old:=texOriginalActualMovingEntryTailZeroTable hp hd hh hr hg D E slotLow
  let back:=phaseSpliceTable (texOriginalActualRetainedLeaveLocalWLeft (a:=TexActualSuccessShiftA p a)
    (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) first) (1:Fin 2) (0:Fin 2)
  phaseSpliceTable old back (phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2))) (0:Fin 4)

end TwoTapes.Physical.Preparation
