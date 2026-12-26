module
public import WindowTexOriginalActualMovingAdvanceAfterShift
public import WindowTexOriginalActualWritebackInitialWall

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalActualMovingAdvanceAfterShiftTable {a b raw : Nat}
    (F : TexSlotCounterLens b raw) (guide : Fin b→Bool) (low : Fin a→Bool) : Table 15 a b :=
  let near:=texOriginalRetainedSeekParentRight (a:=a) guide
  let goLow:=phaseSpliceTable (texOriginalRetainedLeaveRightGuide (a:=a) (b:=b))
    (texOriginalWritebackParkedBLeftTable F.lo) (1:Fin 2) (0:Fin 2)
  let route:=phaseSpliceTable near goLow (1:Fin 2) (0:Fin 4)
  let counter:=phaseSpliceTable route (texSlotCounterAdvanceTable F) (5:Fin 6) (0:Fin 6)
  phaseSpliceTable counter (texOriginalResumeNextSlotLowTable low) (10:Fin 12) (0:Fin 3)

def texOriginalActualMovingAdvanceAfterShiftStop : Fin 15 := 14

def texOriginalActualWritebackInitialWallTable {a b r k : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) : Table 10 a (TexEpochRecordGuideSize r*b) :=
  let seek:=taggedSeekTable .b .reverse (fun _ : Fin a=>false) (texEpochRecordLeftRead hg)
  let crossLeft:=texOriginalActualRetainedLeaveLocalWLeft (a:=a) (b:=TexEpochRecordGuideSize r*b)
  let erase:=texOriginalActualStationaryEdgeTable (a:=a) D hg false
  let crossRight:=texOriginalActualRetainedLeaveStationaryEdge (a:=a) (b:=TexEpochRecordGuideSize r*b)
  let wallSeek:=texOriginalActualShiftChildRightSeek (a:=a) (fun w=>texEpochLaneGuideRead D hg w (Fin.last k))
  let p4:=phaseSpliceTable seek crossLeft (1:Fin 2) (0:Fin 2)
  let p6:=phaseSpliceTable p4 erase (3:Fin 4) (0:Fin 2)
  let p8:=phaseSpliceTable p6 crossRight (5:Fin 6) (0:Fin 2)
  phaseSpliceTable p8 wallSeek (7:Fin 8) (0:Fin 2)

def texOriginalActualWritebackInitialWallStop : Fin 10 := 9

end TwoTapes.Physical.Preparation
