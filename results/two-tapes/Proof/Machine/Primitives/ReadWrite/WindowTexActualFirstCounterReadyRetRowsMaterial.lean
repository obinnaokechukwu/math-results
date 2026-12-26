module
public import WindowTexActualInitialMovingReadyTableMaterial
public import WindowTexOriginalOwnedSlotCounterAdvanceRows

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Distinct first-only correction: the ordinary ready28 return
has old mode 2 unreachable (splice handoff 1 immediately executes
the one paid new erase row and produces 3). Reuse it as the
post-low-stamp scan. The low digit is authored on its existing
leftward tick. All other motions and the erase/terminal rows
remain literal. No additional state or tick is inserted. -/
def texActualFirstCounterReadyRetTableMaterial {a b r k raw : Nat}
    (F : TexSlotCounterLens (TexEpochRecordGuideSize r*b) raw)
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k) :
    Table 4 a (TexEpochRecordGuideSize r*b) :=
  fun q x y=>
    if q=0 then
      if F.lo y then ⟨2,x,F.put y true,.stay,.left⟩
      else ⟨0,x,y,.stay,.left⟩
    else if q=2 then
      if texEpochLaneGuideRead D hg y lane.castSucc then ⟨1,x,y,.stay,.stay⟩
      else ⟨2,x,y,.stay,.left⟩
    else if q=1 then
      ⟨3,x,texEpochLaneGuidePut D hg y lane.castSucc false,.stay,.stay⟩
    else ⟨q,x,y,.stay,.stay⟩

theorem texActualFirstCounterReadyRetLowRowMaterial {a b r k raw : Nat}
    (F : TexSlotCounterLens (TexEpochRecordGuideSize r*b) raw)
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (x : Fin a) (y : Fin (TexEpochRecordGuideSize r*b)) (low : F.lo y=true) :
    texActualFirstCounterReadyRetTableMaterial F D hg lane 0 x y=
      ⟨2,x,F.put y true,.stay,.left⟩ ∧
    F.digit (F.put y true)=true ∧ F.lo (F.put y true)=F.lo y ∧
    F.hi (F.put y true)=F.hi y ∧ F.oldWord (F.put y true)=F.oldWord y :=by
  refine ⟨?_,F.digitPut y true,F.loPut y true,F.hiPut y true,F.oldPut y true⟩
  simp only [texActualFirstCounterReadyRetTableMaterial,ite_true,low]

/-- Same literal first-ready prefix, with only its final reverse
bank changed to the first-index author. Width 28, terminal 27. -/
def texActualFirstCounterMovingReadyTableMaterial {p a b r k raw : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (loB hiB guide : Fin (TexEpochRecordGuideSize r*b)→Bool)
    (F : TexSlotCounterLens (TexEpochRecordGuideSize r*b) raw)
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k) :
    Table 28 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b) :=
  let wall:=texOriginalActualShiftChildRightSeek (a:=TexActualSuccessShiftA p a) (fun w=>texEpochLaneGuideRead D hg w (Fin.last k))
  let cue:=texOriginalActualShiftRetainedCueRows (a:=TexActualSuccessShiftA p a) D hg lane true
  let near:=texOriginalRetainedSeekParentRight (a:=TexActualSuccessShiftA p a) guide
  let high:=phaseSpliceTable near (texOriginalRetainedLeaveRightGuide (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*b)) (1:Fin 2) (0:Fin 2)
  let short:=texActualInitialMovingFreshShortAtHighTableMaterial hw ha hA hp loB hiB
  let slotLow:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  let cap:=texActualMovingFreshCapAtShortTableMaterial loB hiB slotLow
  let ret:=texActualFirstCounterReadyRetTableMaterial (a:=TexActualSuccessShiftA p a) F D hg lane
  let p4:=phaseSpliceTable wall cue (1:Fin 2) (0:Fin 2)
  let p8:=phaseSpliceTable p4 high (3:Fin 4) 0
  let p14:=phaseSpliceTable p8 short (7:Fin 8) 0
  let p24:=phaseSpliceTable p14 cap (13:Fin 14) 0
  phaseSpliceTable p24 ret (23:Fin 24) 0

end TwoTapes.Physical.Preparation
