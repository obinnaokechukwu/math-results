module
public import WindowTexActualMovingFreshNextReadyTableMaterial
public import WindowTexOriginalActualMovingLastDecisionRoundTrip
public import WindowTexOriginalActualShiftFindsActiveStageInlet

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texActualInitialMovingFreshShortAtHighTableMaterial {p a b : Nat}
    (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (loB hiB : Fin b→Bool) :
    Table 6 (TexActualSuccessShiftA p a) b :=
  let short:=texActualMovingNextSlotShortPutMaterial hw ha hA hp
  let low:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
  phaseSpliceTable (texSlotKNavTable 1 short loB hiB)
    (phaseSpliceTable (texOriginalWritebackParkedALeftTable (b:=b) low)
      (texOriginalRetainedSeekParentRight (a:=TexActualSuccessShiftA p a) hiB) (1:Fin 2) (0:Fin 2))
    (1:Fin 2) (0:Fin 4)

/-- The first moving slot has reached A2/W+m, not W-high.
First seek the genuine W wall, stamp a temporary selected cue,
seek the original Bc−1 guide and reach the genuine short high.
Author the new short A ruler and independent record cap then
erase the temporary cue at the real W-high. All banks are
chosen once. -/
def texActualInitialMovingReadyTableMaterial {p a b r k : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (loB hiB guide : Fin (TexEpochRecordGuideSize r*b)→Bool)
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k) :
    Table 28 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b) :=
  let wall:=texOriginalActualShiftChildRightSeek (a:=TexActualSuccessShiftA p a) (fun w=>texEpochLaneGuideRead D hg w (Fin.last k))
  let cue:=texOriginalActualShiftRetainedCueRows (a:=TexActualSuccessShiftA p a) D hg lane true
  let near:=texOriginalRetainedSeekParentRight (a:=TexActualSuccessShiftA p a) guide
  let high:=phaseSpliceTable near (texOriginalRetainedLeaveRightGuide (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*b)) (1:Fin 2) (0:Fin 2)
  let short:=texActualInitialMovingFreshShortAtHighTableMaterial hw ha hA hp loB hiB
  let slotLow:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  let cap:=texActualMovingFreshCapAtShortTableMaterial loB hiB slotLow
  let mark:=fun w=>texEpochLaneGuideRead D hg w lane.castSucc
  let ret:=phaseSpliceTable (taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) mark)
    (texOriginalActualShiftRetainedCueRows (a:=TexActualSuccessShiftA p a) D hg lane false) (1:Fin 2) (0:Fin 2)
  let p4:=phaseSpliceTable wall cue (1:Fin 2) (0:Fin 2)
  let p8:=phaseSpliceTable p4 high (3:Fin 4) 0
  let p14:=phaseSpliceTable p8 short (7:Fin 8) 0
  let p24:=phaseSpliceTable p14 cap (13:Fin 14) 0
  phaseSpliceTable p24 ret (23:Fin 24) 0

def texActualInitialMovingReadyStopMaterial : Fin 28 := 27

end TwoTapes.Physical.Preparation
