module
public import WindowTexActualSelectedCodeThreeBranchSelectorFactorsMaterial
public import WindowTexActualLateCodeThreeSelectedBanksMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The late code3 readback's oldHome reader is the real selected
Bp digit, stripped only of the literal outer guide/header/record
fields. This is an actual decoder, not an arbitrary supplied
oldHome predicate. -/
def texActualSelectedLateCodeThreeOldHomeReadMaterial {b:Nat}
    (h0:0<2*b) (hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (w:Fin (UnitRulerB (TexFixedArithRaw b))) : Bool :=
  let hs:=unaryShortShelfInnerPositive _ (unaryShortShelfInnerPositive _ hb)
  let stripe:=consumedPackedKeepB (consumedInnerPositive _ hs) (unitRulerOld hB w)
  let second:=unaryShortShelfOld hb (unitRulerOld hs stripe)
  decide (stationarySlotPayload (by decide:0<2)
    (consumedPackedKeepB h0 (consumedPackedKeepB hc second))=(1:Fin 2))

theorem texActualSelectedLateCodeThreeOldHomeFactorMaterial {p b r:Nat}
    (hg:0<r) (h0:0<2*b) (hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)) :
    texActualSelectedLateCodeThreeOldHomeReadMaterial h0 hc hb hB
      (stationaryTaggedSlotOld hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) w))))=
      decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2)) := by
  rfl

end TwoTapes.Physical.Preparation
