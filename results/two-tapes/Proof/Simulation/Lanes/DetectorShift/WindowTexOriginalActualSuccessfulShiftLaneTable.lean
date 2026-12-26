module
public import WindowTexOriginalActualActiveStageAuthorsBothCaps
public import WindowTexOriginalActualShiftFindsActiveStageInlet
public import WindowTexOriginalActualShiftReturnsToRetainedCue
public import WindowTexOriginalActualShiftStageSuffixMeasured
public import WindowTexOriginalActualShiftDepositsAndReanchors
public import WindowTexOriginalActualFitStickySplice
public import WindowTexActualEpochClearSelectedGuideSpan
public import WindowTexActualSuccessShiftPrimitiveRows
public import WindowTexOriginalActualWindowShiftEmits
public import WindowTexActualSuccessfulShiftTableAssociationMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Fixed selected-lane shift, after the whole actual fit test
has passed. The two actual retained suffix terminals (empty
or nonempty append) enter the very same final bank. No extra
tick, runtime width or synthetic pose is encoded in these rows. -/
def texOriginalActualSuccessfulShiftLaneTable {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (slotLow shortHigh : Fin (TexActualSuccessShiftA p a)→Bool)
    (parentRight highB lowB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool) :
    Table 73 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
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
  let a46:=phaseSpliceTable a12 author (11:Fin 12) (0:Fin 34)
  let a50:=phaseSpliceTable a46 cueReturn (45:Fin 46) (0:Fin 4)
  let a59:=phaseSpliceTable a50 suffix (49:Fin 50) (0:Fin 9)
  texOriginalActualFitStickySplice a59 final (54:Fin 59) (58:Fin 59) (0:Fin 14) (0:Fin 14)

/-- Grouped proof view only. The measured proof transports across the
explicit exact original table equality below. -/
def texActualSuccessfulShiftLaneGroupedTableMaterial {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (slotLow shortHigh : Fin (TexActualSuccessShiftA p a)→Bool)
    (parentRight highB lowB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool) :
    Table 73 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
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
  let tail:=texOriginalActualFitStickySplice suffix final (4:Fin 9) (8:Fin 9) (0:Fin 14) (0:Fin 14)
  let a50:=phaseSpliceTable a12 middle (11:Fin 12) (0:Fin 38)
  phaseSpliceTable a50 tail (49:Fin 50) (0:Fin 23)

/-- The original literal flat table is retained as the actual P
member. Its grouped proof view is explicitly equal on every row,
by the finite generic whole-instruction association theorem. -/
theorem texActualSuccessfulShiftLaneTableGroupingMaterial {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (slotLow shortHigh : Fin (TexActualSuccessShiftA p a)→Bool)
    (parentRight highB lowB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool) :
    texOriginalActualSuccessfulShiftLaneTable hp hd hh hr hg D E lane slotLow shortHigh parentRight highB lowB=
      texActualSuccessfulShiftLaneGroupedTableMaterial hp hd hh hr hg D E lane slotLow shortHigh parentRight highB lowB := by
  exact texActualShiftFlatGroupedTableMaterial _ _ _ _ _

def texOriginalActualSuccessfulShiftLaneStop : Fin 73 := 72

end TwoTapes.Physical.Preparation
