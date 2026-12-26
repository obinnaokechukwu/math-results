module
public import WindowTexOriginalActualMovingPostAdvanceWallTables
public import WindowTexActualMovingFreshNextReadyTableMaterial
public import WindowTexActualR6MovingPostFlagTablesMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texActualMovingSuccessContinuationTableMaterial {p a b ar r k : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (F : TexSlotCounterLens (TexEpochRecordGuideSize r*b) ar)
    (loB hiB guide : Fin (TexEpochRecordGuideSize r*b) → Bool)
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r) (lane : Fin k) :
    Table 49 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b) :=
  let low:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  let cue:=texOriginalActualShiftRetainedCueRows (a:=TexActualSuccessShiftA p a) D hg lane true
  let flag:=texOriginalActualRetireSavedAndFlagTable (a:=TexSelectedAllocatorFullA p a) hg true
  let advance:=texOriginalActualMovingAdvanceAfterShiftTable F guide low
  let ready:=texActualMovingFreshNextReadyTableMaterial hN hw ha hA hp F loB hiB D hg lane
  let first:=phaseSpliceTable cue flag (1:Fin 2) (0:Fin 6)
  let second:=phaseSpliceTable first advance (7:Fin 8) (0:Fin 15)
  phaseSpliceTable second ready (22:Fin 23) (0:Fin 26)

def texActualMovingSuccessContinuationStopMaterial : Fin 49 := 48

end TwoTapes.Physical.Preparation
