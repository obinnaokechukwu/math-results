module
public import WindowTexActualFirstCounterReadyRetRowsMaterial
public import WindowTexActualR6MovingPrefixStaticMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Distinct literal first-only ready choice. The decision20,
saver14k and every range offset remain the genuine original ones.
Only the ready28 bank's existing low-digit row and spare mode are
reassigned. Choose this factory at the outset of the same P. -/
def texActualR6ConcreteFirstCounterMovingPreparationBanksMaterial {p a b k g r : Nat}
    (hk:0<k) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg:0<r) (D:(Fin (k+1)→Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g) (filler:Fin g) :
    TexActualR6MovingPreparationBanksMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b) :=
  let old:=texActualR6ConcreteMovingPreparationBanksMaterial hk hN hw ha hA b0 hc hb hp hB hd hh hr hg D E filler
  let lane:Fin k:=⟨0,hk⟩
  let gr:=texEpochRecordGuidePos hg
  let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
  let guide:=fun w=>decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr w=1)
  let loB:=fun w=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
  let hiB:=fun w=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
  {old with ready:=texActualFirstCounterMovingReadyTableMaterial hN hw ha hA hp loB hiB guide F D hg lane}

end TwoTapes.Physical.Preparation
