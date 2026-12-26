module
public import WindowTexActualSelectedEnlargedCorrectedMovingRestMaterial
public import WindowTexActualR6MovingEntrySuffixMaterial
public import WindowTexActualR6MovingReturnSuffixMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Distinct actual concrete moving controller: the native range17
entry26, range10 returned readback+lanes and decision, then
corrected initial readiness and true unchanged fit/shift/post.
Every finite width is literal, including movingCopy. The separate
late/failed/direct continuation is passed as its actual chosen
static rest from outset. -/
def texActualSelectedEnlargedCorrectedMovingEntryReturnRestMaterial {q p a b k g r : Nat}
    (hk : 0<k) (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<r) (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (filler : Fin g)
    (blocks K allLanes ingress : Nat) :
    let movingCopy:=texOriginalActualMovingFullReturnCount K k+20
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy (texActualDetectorAllFitCount k)
      (texOriginalActualAllSuccessfulShiftCount k) (112+(k+116)*(k-1+1)) allLanes ingress
    (Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b)) →
    Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b) :=
  fun rest=>
    let movingCopy:=texOriginalActualMovingFullReturnCount K k+20
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy (texActualDetectorAllFitCount k)
      (texOriginalActualAllSuccessfulShiftCount k) (112+(k+116)*(k-1+1)) allLanes ingress
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    let guide:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
    let loB:=fun w=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let hiB:=fun w=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let movingTable:=texActualR6ConcreteMovingEntryTableMaterial hN hw ha hA h0 hc hb hp hB hd hh hr hg D E
    let body:=texOriginalActualMovingFullReturnTable (K:=K) hk ha0 hN hw ha hA hp hd hh hr hg D E loB hiB
    let decision:=texOriginalActualMovingLastDecisionTable (a:=TexActualSuccessShiftA p a) F D hg ⟨0,hk⟩ guide
    let returnRest:=texActualR6MovingReturnSuffixMaterial (K:=K) (k:=k) W rfl rfl rfl body decision rest
    let entryRest:=texActualR6MovingEntrySuffixMaterial W movingTable returnRest
    texActualSelectedEnlargedCorrectedMovingRestMaterial hk ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D E filler
      blocks K movingCopy allLanes ingress entryRest

end TwoTapes.Physical.Preparation
