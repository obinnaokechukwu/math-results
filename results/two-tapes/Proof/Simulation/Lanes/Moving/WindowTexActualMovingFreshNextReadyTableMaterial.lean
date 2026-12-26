module
public import WindowTexActualMovingNextSlotShortPutMaterial
public import WindowTexActualSuccessShiftCapPairMaterial
public import WindowTexOriginalDirectActuallyClearsAndAuthorsRecordHigh
public import WindowTexOriginalWritebackActualBothHomes
public import WindowTexOriginalRetainedRightGuideMaterial
public import WindowTexOriginalLaterDirectCounterLowActuallyReachesShortHigh
public import WindowTexOriginalActualShiftReturnsToRetainedCue

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texActualMovingNextSlotShortGuideTableMaterial {p a b ar : Nat}
    (_hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (F : TexSlotCounterLens b ar) (loB hiB : Fin b → Bool) :
    Table 10 (TexActualSuccessShiftA p a) b :=
  let short := texActualMovingNextSlotShortPutMaterial hw ha hA hp
  let shortRead := texActualDetectorFixedShortRead hp ha hA
  let low := fun w=>rulerLowBit (shortRead w)
  let _high := fun w=>rulerHighBit (shortRead w)
  let seek := texOriginalSiblingCounterHighSeek (a:=TexActualSuccessShiftA p a) F.hi
  let author := phaseSpliceTable (texSlotKNavTable 1 short loB hiB)
      (phaseSpliceTable (texOriginalWritebackParkedALeftTable (b:=b) low)
        (texOriginalRetainedSeekParentRight (a:=TexActualSuccessShiftA p a) hiB) (1:Fin 2) (0:Fin 2))
      (1:Fin 2) (phaseSpliceOldMode 2 (0:Fin 2))
  let doneAuthor := phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2))
  let inlet := phaseSpliceTable seek author (1:Fin 2) (phaseSpliceOldMode 4 (0:Fin 2))
  let doneInlet := phaseSpliceNewMode 2 doneAuthor
  let back := texOriginalWritebackParkedBLeftTable (a:=TexActualSuccessShiftA p a) F.lo
  phaseSpliceTable inlet back doneInlet (0:Fin 2)

def texActualMovingFreshCapAtShortTableMaterial {p a b : Nat}
    (loB hiB : Fin b → Bool) (slotLow : Fin (TexActualSuccessShiftA p a) → Bool) :
    Table 10 (TexActualSuccessShiftA p a) b :=
  let nav:=texSlotKNavTable 4 (fun w _ _=>texEpochSlotOneWindowCapPut w false) loB hiB
  let finish:=texOriginalDirectFinishFreshRecordHigh (b:=b) (fun w=>texEpochSlotOneWindowCapPut w true)
  let author:=phaseSpliceTable nav finish (4:Fin 5) (0:Fin 3)
  phaseSpliceTable author (texOriginalWritebackParkedALeftTable (b:=b) slotLow) (7:Fin 8) (0:Fin 2)

def texActualMovingFreshNextReadyTableMaterial {p a b ar r k : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (F : TexSlotCounterLens (TexEpochRecordGuideSize r*b) ar)
    (loB hiB : Fin (TexEpochRecordGuideSize r*b) → Bool)
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r) (lane : Fin k) :
    Table 26 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b) :=
  let short:=texActualMovingNextSlotShortGuideTableMaterial hN hw ha hA hp F loB hiB
  let highSeek:=texOriginalSiblingCounterHighSeek (a:=TexActualSuccessShiftA p a) F.hi
  let slotLow:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  let cap:=texActualMovingFreshCapAtShortTableMaterial loB hiB slotLow
  let mark:=fun w=>texEpochLaneGuideRead D hg w lane.castSucc
  let ret:=phaseSpliceTable (taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) mark)
    (texOriginalActualShiftRetainedCueRows (a:=TexActualSuccessShiftA p a) D hg lane false) (1:Fin 2) (0:Fin 2)
  let high:=phaseSpliceTable short highSeek (9:Fin 10) (0:Fin 2)
  let withCap:=phaseSpliceTable high cap (11:Fin 12) (0:Fin 10)
  phaseSpliceTable withCap ret (21:Fin 22) (0:Fin 4)

def texActualMovingFreshNextReadyStopMaterial : Fin 26 := 25

end TwoTapes.Physical.Preparation
