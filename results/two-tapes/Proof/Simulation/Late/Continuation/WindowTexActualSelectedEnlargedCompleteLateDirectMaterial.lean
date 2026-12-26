module
public import WindowTexActualR6LateCodeThreeRangeOneDirectMaterial
public import WindowTexActualR6FailedLateContinuationDirectMaterial
public import WindowTexActualR6LateRangeThreeDirectMaterial
public import WindowTexActualR6SelectedLateRangeTwoConcreteBanksMaterial
public import WindowTexActualR6LateRangeTwoLayoutMaterial
public import WindowTexActualLateCodeThreeSelectedBanksMaterial
public import WindowTexActualSelectedLateCodeThreeOldHomeReadMaterial
public import WindowTexActualSelectedCodeThreeBranchSelectorFactorsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Once chosen literal direct continuation for the enlarged selected
controller. The actual selected late range2 bank, range3 repaint,
range4/7 failed route and branch19, and all code3 range1 banks are
composed using the same native reads and actual packed writers.
Every row owner is fixed before the parent run; no whole-table
identity to a previous variant is asserted. Other rows remain the
explicit underlying static continuation. -/
def texActualSelectedEnlargedCompleteLateDirectMaterial {q p a b g r : Nat}
    (W : TexActualR6CoreWidthsMaterial) (hk : 0<W.lanes)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p)
    (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<r) (E : Fin p≃TexOriginalLogicalRecord W.lanes g) (filler : Fin g)
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b)) :
    Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b) :=
  let gr:=texEpochRecordGuidePos hg
  let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
  let guide:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
  let loB:=fun w=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
  let hiB:=fun w=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
  let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
  let low:=fun w=>rulerLowBit (unitRulerBits (nav w))
  let homeA:=fun w=>texSelectedAllocatorRawOrigin ha0 (nav w)
  let view:=fun w:Fin (TexEpochRecordGuideSize r*(8*(2*(p*(4*(4*(4*(4*(2*b)))))))))=>
    stationarySlotPayload (by decide:0<8) (stationarySlotOld gr w)
  let homeB:=fun w=>decide (stationarySlotPayload (h:=4) (by decide:0<2) (view w)=1)
  let shortLoB:=fun w=>rulerLowBit (stationarySlotOld (h:=4) (by decide:0<2) (view w))
  let shortHiB:=fun w=>rulerHighBit (stationarySlotOld (h:=4) (by decide:0<2) (view w))
  let oldHome:=texActualSelectedLateCodeThreeOldHomeReadMaterial h0 hc hb hB
  let blank:=E.symm (fun _=>(filler,false))
  let C:=texActualLateCodeThreeSelectedBanksMaterial hN hw ha hA hp hd hh hr gr E blank F shortLoB shortHiB oldHome
  let R2:=texActualR6LateRangeTwoDirectMaterial W
    (texActualR6SelectedLateRangeTwoConcreteBanksMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg hk E) rest
  let R3:=texActualR6LateRangeThreeDirectMaterial W ha0 hN hw ha hA hp loB hiB R2
  let failed:=texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA texEpochSlotOneWindowCap homeB R3
  texActualR6LateCodeThreeRangeOneDirectMaterial W hk C failed

end TwoTapes.Physical.Preparation
