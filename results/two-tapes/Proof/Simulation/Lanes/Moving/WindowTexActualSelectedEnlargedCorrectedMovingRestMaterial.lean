module
public import WindowTexActualR6ConcreteFirstCounterMovingPreparationBanksMaterial
public import WindowTexActualR6MovingFitShiftSuffixMaterial
public import WindowTexActualR6MovingPostSuffixOutsideMaterial
public import WindowTexActualR6EnlargedSelectedStartupWidthsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The chosen literal moving suffix at compile-time widths,
including distinct first-only corrected ready, unchanged genuine
decision/saver/incoming, fit and shift, and original measured post
banks. Later child-entry/return/late direct rows remain the
explicit rest argument until their exact static owner is chosen.
No execution is assumed and no old whole P identity. -/
def texActualSelectedEnlargedCorrectedMovingRestMaterial {q p a b k g r : Nat}
    (hk : 0<k) (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<r) (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (filler : Fin g)
    (blocks K movingCopy allLanes ingress : Nat) :
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy (texActualDetectorAllFitCount k)
      (texOriginalActualAllSuccessfulShiftCount k) (112+(k+116)*(k-1+1)) allLanes ingress
    (Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b)) →
    Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b) :=
  fun rest=>
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy (texActualDetectorAllFitCount k)
      (texOriginalActualAllSuccessfulShiftCount k) (112+(k+116)*(k-1+1)) allLanes ingress
    let lo:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
    let hi:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
    let slotLow:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    let guide:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
    let loB:=fun w=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) w)))
    let hiB:=fun w=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) w)))
    let prep:=texActualR6ConcreteFirstCounterMovingPreparationBanksMaterial hk hN hw ha hA h0 hc hb hp hB hd hh hr hg D E filler
    let incoming:=texActualAllMovingIncomingTableMaterial hk hp hd hh hr hg D E lo hi slotLow
    let post:=texActualR6ConcreteMovingPostBanksMaterial hk ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D E
    let preRest:=texActualR6MovingPrefixSuffixMaterial W prep incoming rest
    let postRest:=texActualR6MovingPostSuffixMaterial W rfl post preRest
    texActualR6MovingFitShiftSuffixMaterial W rfl rfl rfl hk hp hd hh hr hg D E lo hi slotLow guide hiB loB postRest

end TwoTapes.Physical.Preparation
