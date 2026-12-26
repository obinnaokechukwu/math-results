module
public import WindowTexOriginalActualSuccessfulShiftPrefix
public import WindowTexOriginalActualSuccessfulShiftMiddle
public import WindowTexOriginalActualSuccessfulShiftTail
import WindowTexActualSuccessfulShiftLaneMeasuredCompactMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Measured actual selected shift on the one literal 73-mode
table. The physical prefix, stage author, retained/saved read
and full-value deposit consume one another's exact attained
configurations. No shifted logical chart is a hypothesis. -/
theorem texOriginalActualSuccessfulShiftLaneMeasured {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (slotLow shortHigh : Fin (TexActualSuccessShiftA p a)→Bool)
    (parentRight highB lowB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (lowOld : ∀ x y,stationarySlotOld (by decide : 0<2) x=stationarySlotOld (by decide : 0<2) y→slotLow x=slotLow y)
    (highOld : ∀ x y,stationarySlotOld (by decide : 0<2) x=stationarySlotOld (by decide : 0<2) y→shortHigh x=shortHigh y)
    (lowRaw : ∀ x y,texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) x)=texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) y)→slotLow x=slotLow y)
    (highRaw : ∀ x y,texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) x)=texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) y)→shortHigh x=shortHigh y)
    (rightFactor : ∀ x y,stationarySlotOld (texEpochRecordGuidePos hg) x=stationarySlotOld (texEpochRecordGuidePos hg) y→parentRight x=parentRight y)
    (c : Configuration 73 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) (entry : c.state=0)
    (Aj W Bc : Int) (m used n K : Nat) (mp : 0<m) (fit : used≤m) (np : 10≤n) (Kp : 8≤K)
    (atA : c.headA=Aj) (atB : c.headB=W+Int.ofNat (6*m)) (layout : Bc=W+Int.ofNat ((n+2)*m))
    (prefixChart : ∀ i<m,let w:=c.tapeA (Aj+Int.ofNat i); (texEpochIncomingSlotDatum hp E w lane).2=decide (i<used) ∧ shortHigh w=decide (i+1=m))
    (lowChart : ∀ i≤7*m,slotLow (c.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (bChart : ∀ i<m,let y:=c.tapeB (signedRulerAddress (Bc-2) .left i); highB y=decide (i=0) ∧ lowB y=decide (i+1=m))
    (zeroOutside : ∀ z,W+Int.ofNat (6*m)<z→z≤Bc-2 →texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=false)
    (rightChart : ∀ z,W≤z→z≤Bc-1 →parentRight (c.tapeB z)=decide (z=Bc-1))
    (wallChart : ∀ z,W≤z→z≤W+Int.ofNat (8*m)→texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (leftChart : ∀ z,W≤z→z≤W+Int.ofNat (6*m)→texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W))
    (savedLeft : ∀ i≤m+1,texEpochRecordLeftRead hg (c.tapeB (W+Int.ofNat (6*m)+Int.ofNat i))=decide (i=m+1))
    (ownsA ownsB writesA writesB : Int→Prop)
    (wholeLease : ∀ i<K*m,ownsA (Aj+Int.ofNat i))
    (emitGrant : ∀ i<m,writesA (Aj+Int.ofNat i))
    (stageGrant : ∀ i≤6*m,writesA (Aj+Int.ofNat (m+i)))
    (bLease : ∀ z,W≤z→z≤Bc-1 → ownsB z)
    (wGrant : ∀ i≤6*m,writesB (W+Int.ofNat i)) :
    let clear:=texEpochClearSelectedStationaryGuideTable (a:=TexActualSuccessShiftA p a) (b:=TexOriginalSharedFrameB p b) D hg lane
    let emit:=texOriginalActualWindowShiftEmitRows hp hd hh hr hg E lane shortHigh
    let cue:=texOriginalActualShiftRetainedCueRows (a:=TexActualSuccessShiftA p a) D hg lane true
    let seek:=texOriginalActualShiftChildRightSeek (a:=TexActualSuccessShiftA p a) parentRight
    let back:=texActualSuccessShiftLeaveBLeft (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    let cross:=texActualSuccessShiftLeaveARight (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    let inlet:=phaseSpliceTable (phaseSpliceTable seek back (1:Fin 2) (0:Fin 2)) cross (3:Fin 4) (0:Fin 2)
    let paint:=texEpochSlotOneWindowCapClearPairs (p:=p) (a:=a) highB lowB 5
    let stamp:=texEpochSlotOneFinalWindowCapTable (p:=p) (a:=a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    let first:=phaseSpliceTable paint stamp (23:Fin 24) (0:Fin 2)
    let seekLow:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) slotLow .left .stay false
    let seekHigh:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) shortHigh .right .stay false
    let near:=phaseSpliceTable (phaseSpliceTable seekLow seekHigh (1:Fin 2) (0:Fin 2)) cross (3:Fin 4) (0:Fin 2)
    let author:=phaseSpliceTable (phaseSpliceTable first near (25:Fin 26) (0:Fin 6)) stamp (31:Fin 32) (0:Fin 2)
    let mark:=fun w=>texEpochLaneGuideRead D hg w lane.castSucc
    let cueReturn:=phaseSpliceTable
      (taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) mark)
      (texOriginalActualShiftRetainedCueRows (a:=TexActualSuccessShiftA p a) D hg lane false) (1:Fin 2) (0:Fin 2)
    let wall:=fun w=>texEpochLaneGuideRead D hg w (Fin.last k)
    let suffix:=texOriginalActualShiftStageSuffixTable hp hd hh hr hg E lane wall
    let stageCross:=texOriginalActualStageLeaveFar (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    let stageSeek:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
      (texEpochSlotOneWindowCap (p:=p) (a:=a)) .left .stay false
    let erase:=texOriginalActualStageNearErase (p:=p) (a:=a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    let stageReturn:=phaseSpliceTable (phaseSpliceTable stageCross stageSeek (1:Fin 2) (0:Fin 2)) erase (3:Fin 4) (0:Fin 2)
    let windowReturn:=phaseSpliceTable
      (taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) wall)
      (taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) (texEpochRecordLeftRead hg))
      (1:Fin 2) (0:Fin 2)
    let prepare:=phaseSpliceTable stageReturn windowReturn (5:Fin 6) (0:Fin 4)
    let deposit:=texEpochInitialWindowDepositSignedTable (a:=a) hp hd hh hr E lane hg false
    let write:=phaseSpliceTable prepare deposit (9:Fin 10) (0:Fin 2)
    let final:=phaseSpliceTable write seekLow (11:Fin 12) (0:Fin 2)
    let a4:=phaseSpliceTable clear emit (1:Fin 2) (0:Fin 2)
    let a6:=phaseSpliceTable a4 cue (3:Fin 4) (0:Fin 2)
    let a12:=phaseSpliceTable a6 inlet (5:Fin 6) (0:Fin 6)
    let middle:=phaseSpliceTable author cueReturn (33:Fin 34) (0:Fin 4)
    let _tail:=texOriginalActualFitStickySplice suffix final (4:Fin 9) (8:Fin 9) (0:Fin 14) (0:Fin 14)
    let _a50:=phaseSpliceTable a12 middle (11:Fin 12) (0:Fin 38)
    let T:=texOriginalActualSuccessfulShiftLaneTable hp hd hh hr hg D E lane slotLow shortHigh parentRight highB lowB
    let pPaid:=(6*m+1)+m+1+(((Bc-1)-(W+Int.ofNat used)).toNat+1+1+1)
    let mPaid:=6*(m+m)+1+(7*m+1+m+1)+1+(((Bc-2)-(W+Int.ofNat used)).toNat+1+1)
    let span:=6*m-used
    let S:=W+Int.ofNat (7*m+1)
    let tPaid:=((span+1)+(m+2)+used)+((1+6*m+1)+((S+Int.ofNat (used-1)-(W+Int.ofNat (6*m))).toNat+1+(6*m+1))+(6*m+1)+(7*m+1))
    let paid:=pPaid+mPaid+tPaid
    let R:=run T c
    let y:=R paid
    TexOriginalMeasuredWriteBank T c paid y ownsA ownsB ∧ y.state=texOriginalActualSuccessfulShiftLaneStop ∧
    y.headA=Aj ∧ y.headB=W+Int.ofNat (6*m) ∧
    (∀ i<used,texEpochIncomingSlotDatum hp E (y.tapeA (Aj+Int.ofNat i)) lane=
      ((texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (W+Int.ofNat i))) lane).1,true)) ∧
    (∀ i<m,(texEpochIncomingSlotDatum hp E (y.tapeA (Aj+Int.ofNat i)) lane).2=decide (i<used)) ∧
    (∀ i≤6*m,texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (y.tapeB (W+Int.ofNat i))) lane=
      if i≤span then texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (c.tapeB (W+Int.ofNat (used+i)))) lane
      else ((texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (c.tapeB (S+Int.ofNat (i-(span+1))))) lane).1,false)) ∧
    (∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E (y.tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) ∧
    (∀ j≠lane,∀ z,texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)) j=
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) j) ∧
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z))) ∧
    (∀ z,z<W∨W+Int.ofNat (6*m)<z→y.tapeB z=c.tapeB z) ∧
    (∀ z,texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) (y.tapeA z))=
      texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) (c.tapeA z))) ∧
    (∀ v,texEpochRecordLeftRead hg (y.tapeB v)=texEpochRecordLeftRead hg (c.tapeB v)) ∧
    (∀ v j,j≠lane.castSucc→texEpochLaneGuideRead D hg (y.tapeB v) j=texEpochLaneGuideRead D hg (c.tapeB v) j) ∧
    (∀ v,W≤v→v≤W+Int.ofNat (6*m)→texEpochLaneGuideRead D hg (y.tapeB v) lane.castSucc=false) ∧
    paid≤(2*n+82)*m := by
  intro clear emit cue seek back cross inlet paint stamp first seekLow seekHigh near author mark cueReturn wall suffix stageCross stageSeek erase stageReturn windowReturn prepare deposit write final a4 a6 a12 middle tail a50 T pPaid mPaid span S tPaid paid R y
  exact texActualSuccessfulShiftLaneMeasuredCompactMaterial hp hd hh hr hg hA D E lane slotLow shortHigh parentRight highB lowB lowOld highOld lowRaw highRaw rightFactor c entry Aj W Bc m used n K mp fit np Kp atA atB layout prefixChart lowChart bChart zeroOutside rightChart wallChart leftChart savedLeft ownsA ownsB writesA writesB wholeLease emitGrant stageGrant bLease wGrant

end TwoTapes.Physical.Preparation
