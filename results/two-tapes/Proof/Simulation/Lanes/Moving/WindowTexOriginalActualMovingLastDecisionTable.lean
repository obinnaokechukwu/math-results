module
public import WindowTexOriginalActualMovingLastDecisionRoundTrip

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalActualMovingLastDecisionTable {a b r k raw : Nat}
    (F : TexSlotCounterLens (TexEpochRecordGuideSize r*b) raw)
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (guide : Fin (TexEpochRecordGuideSize r*b)→Bool) :
    Table 20 a (TexEpochRecordGuideSize r*b) :=
  let cue:=texOriginalActualShiftRetainedCueRows (a:=a) D hg lane true
  let near:=texOriginalRetainedSeekParentRight (a:=a) guide
  let goLow:=phaseSpliceTable (texOriginalRetainedLeaveRightGuide (a:=a) (b:=TexEpochRecordGuideSize r*b))
      (texOriginalWritebackParkedBLeftTable F.lo) (1:Fin 2) (0:Fin 2)
  let route:=phaseSpliceTable near goLow (1:Fin 2) (0:Fin 4)
  let read:=texOriginalActualLastCounterReadRows (a:=a) F
  let decideBank:=phaseSpliceTable route read (5:Fin 6) (0:Fin 4)
  let first:=phaseSpliceTable cue decideBank (1:Fin 2) (0:Fin 10)
  let mark:=fun w=>texEpochLaneGuideRead D hg w lane.castSucc
  let ret:=phaseSpliceTable (taggedSeekTable .b .reverse (fun _ : Fin a=>false) mark)
      (texOriginalActualShiftRetainedCueRows (a:=a) D hg lane false) (1:Fin 2) (0:Fin 2)
  texOriginalActualFitStickySplice first (texOriginalActualCounterReturnBoth ret)
      (10:Fin 12) (11:Fin 12) (0:Fin 8) (4:Fin 8)

def texOriginalActualMovingOrdinaryStop : Fin 20 := 15
def texOriginalActualMovingLastStop : Fin 20 := 19

end TwoTapes.Physical.Preparation
