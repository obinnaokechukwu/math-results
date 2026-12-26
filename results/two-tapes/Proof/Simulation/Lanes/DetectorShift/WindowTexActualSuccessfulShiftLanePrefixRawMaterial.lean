module
public import WindowTexOriginalActualSuccessfulShiftPrefix
public import WindowTexOriginalActualSuccessfulShiftTail

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact physical prefix, unchanged paid run/table and all previous
observations, strengthening protected A equality to the actual raw A observer
using the already-native factor theorem. No new physical premise. -/
theorem texActualSuccessfulShiftLanePrefixRawMaterial {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (hA : 0<TexActualDetectorDeepRawA a)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (shortHigh : Fin (TexActualSuccessShiftA p a)→Bool)
    (parentRight : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (rightFactor : ∀ x y,stationarySlotOld (texEpochRecordGuidePos hg) x=stationarySlotOld (texEpochRecordGuidePos hg) y→parentRight x=parentRight y)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (Aj W Bc : Int) (m used n : Nat) (mp : 0<m) (fit : used≤m) (np : 0<n)
    (atA : c.headA=Aj) (atB : c.headB=W+Int.ofNat (6*m)) (layout : Bc=W+Int.ofNat ((n+2)*m))
    (left : ∀ i≤6*m,texEpochRecordLeftRead hg (c.tapeB (W+Int.ofNat i))=decide (i=0))
    (prefixChart : ∀ i<m,let w:=c.tapeA (Aj+Int.ofNat i); (texEpochIncomingSlotDatum hp E w lane).2=decide (i<used) ∧ shortHigh w=decide (i+1=m))
    (zeroOutside : ∀ z,W+Int.ofNat (6*m)<z→z≤Bc-2 →texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=false)
    (rightChart : ∀ z,W≤z→z≤Bc-1 →parentRight (c.tapeB z)=decide (z=Bc-1))
    (ownsA ownsB writesA writesB : Int→Prop)
    (leaseA : ∀ i<m,ownsA (Aj+Int.ofNat i) ∧ writesA (Aj+Int.ofNat i))
    (nearA : ownsA (Aj+Int.ofNat m))
    (leaseB : ∀ z,W≤z→z≤Bc-1∨z≤W+Int.ofNat (6*m)→ ownsB z)
    (grantB : ∀ i≤6*m,writesB (W+Int.ofNat i)) :
    let clear:=texEpochClearSelectedStationaryGuideTable (a:=TexActualSuccessShiftA p a) (b:=TexOriginalSharedFrameB p b) D hg lane
    let emit:=texOriginalActualWindowShiftEmitRows hp hd hh hr hg E lane shortHigh
    let cue:=texOriginalActualShiftRetainedCueRows (a:=TexActualSuccessShiftA p a) D hg lane true
    let seek:=texOriginalActualShiftChildRightSeek (a:=TexActualSuccessShiftA p a) parentRight
    let back:=texActualSuccessShiftLeaveBLeft (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    let cross:=texActualSuccessShiftLeaveARight (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    let inlet:=phaseSpliceTable (phaseSpliceTable seek back (1:Fin 2) (0:Fin 2)) cross (3:Fin 4) (0:Fin 2)
    let a4:=phaseSpliceTable clear emit (1:Fin 2) (0:Fin 2)
    let a6:=phaseSpliceTable a4 cue (3:Fin 4) (0:Fin 2)
    let T:=phaseSpliceTable a6 inlet (5:Fin 6) (0:Fin 6)
    let seed:=phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))
    let d:=((Bc-1)-(W+Int.ofNat used)).toNat+1
    let paid:=(6*m+1)+m+1+(d+1+1)
    let R:=run T seed
    let y:=R paid
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB ∧ y.state=11 ∧
    y.headA=Aj+Int.ofNat m ∧ y.headB=Bc-2 ∧
    (∀ i<used,texEpochIncomingSlotDatum hp E (y.tapeA (Aj+Int.ofNat i)) lane=
      ((texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (W+Int.ofNat i))) lane).1,true)) ∧
    (∀ i<m,(texEpochIncomingSlotDatum hp E (y.tapeA (Aj+Int.ofNat i)) lane).2=decide (i<used)) ∧
    (∀ z,texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) (y.tapeA z))=
      texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) (c.tapeA z))) ∧
    (∀ l≠lane,∀ z,texEpochIncomingSlotDatum hp E (y.tapeA z) l=texEpochIncomingSlotDatum hp E (c.tapeA z) l) ∧
    (∀ z,¬writesA z→y.tapeA z=c.tapeA z) ∧
    (∀ z,W≤z→z≤Bc-2 →texEpochLaneGuideRead D hg (y.tapeB z) lane.castSucc=decide (z=W+Int.ofNat used)) ∧
    (∀ z,∀ l,l≠lane.castSucc→texEpochLaneGuideRead D hg (y.tapeB z) l=texEpochLaneGuideRead D hg (c.tapeB z) l) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ z,z<W∨W+Int.ofNat (6*m)<z→y.tapeB z=c.tapeB z) ∧ paid≤(n+13)*m := by
  intro clear emit cue seek back cross inlet a4 a6 T seed d paid R y
  have actual := texOriginalActualSuccessfulShiftPrefix hp hd hh hr hg D E lane shortHigh parentRight rightFactor c entry Aj W Bc m used n mp fit np
    atA atB layout left prefixChart zeroOutside rightChart ownsA ownsB writesA writesB leaseA nearA leaseB grantB
  obtain ⟨measured,mode,headA,headB,emitted,valid,keep,otherA,offA,cued,otherB,leftB,rawB,offB,bound⟩ := actual
  have rawA (z : Int) : texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) (y.tapeA z))=
      texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) (c.tapeA z)) :=
    texActualShiftPreparedRawProtectedMaterial (p:=p) (a:=a) hA hp _ _ (keep z)
  exact ⟨measured,mode,headA,headB,emitted,valid,rawA,otherA,offA,cued,otherB,leftB,rawB,offB,bound⟩

end TwoTapes.Physical.Preparation
