module
public import WindowTexCanonicalActualCountdownLens
public import WindowTexActualMovingPostCountdownTableMaterial
public import WindowTexActualMovingSuccessContinuationTableMaterial
public import WindowTexActualAllMovingWritebackTableMaterial
public import WindowTexOriginalActualMovingLastDecisionTable
public import WindowTexOriginalActualMovingFailedReanchor
public import WindowTexOriginalActualMovingLastHome

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The literal complete nine postmoving banks on the real selected
allocator A/B carrier. Fixed count and guide lenses are the actual
dedicated allocator fields and the already authenticated selected
lane0 scratch; there is no independent post outcome or arbitrary
arithmetic observer. This is the static physical table factory,
not a measured-run claim. -/
def texActualR6ConcreteMovingPostBanksMaterial {p a b k g lanes : Nat} (hk : 0<k)
    (a0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (b0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<lanes)
    (D : (Fin (k+1) → Bool)≃Fin lanes) (E : Fin p≃TexOriginalLogicalRecord k g) :
    TexActualR6MovingPostBanksMaterial k (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize lanes*TexFixedArithFullB p b) :=
  let lane : Fin k:=⟨0,hk⟩
  let gr:=texEpochRecordGuidePos hg
  let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
  let guide:=fun w=>decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr w=1)
  let low:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  let loB:=fun w=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
  let hiB:=fun w=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
  let G:=texCanonicalActualCountdownLens hk hg b0 hc hb hp hB hd hh hr E
  ⟨texActualMovingSuccessContinuationTableMaterial hN hw ha hA hp F loB hiB guide D hg lane,
    texOriginalActualRetireSavedAndFlagTable hg false,
    texOriginalActualPostShiftFlagTable false,
    texOriginalActualWritebackCountdownResetTable F G guide low,
    texOriginalActualWritebackInitialWallTable D hg,
    texOriginalActualAllMovingWritebackTable hk a0 hN hw ha hA hp hd hh hr hg D E,
    texOriginalActualMovingLastDecisionTable F D hg lane guide,
    texOriginalActualMovingFailedReanchorTable F guide,
    texOriginalActualMovingLastHomeTable guide⟩


end TwoTapes.Physical.Preparation
