module
public import WindowTexActualSuccessShiftMirrorRawControlMaterial
public import WindowTexFixedAllocatorBEnriched
public import WindowTexActualOuterGuideSlotCounterLens
public import WindowTexRefinedActualFullBpPut

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual nested nonrecord raw control determines the exact
deepest dedicated arithmetic carrier after the physical record/header
and short-ruler projections. -/
theorem texActualAllocatorMirrorRawArithmeticFactorMaterial
    {p b g : Nat} (hg : 0<g)
    (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (x y : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) :
    let gr:=texEpochRecordGuidePos hg
    let wx:=@stationarySlotOld (TexEpochRecordGuideSize g) (TexFixedArithFullB p b) gr x
    let wy:=@stationarySlotOld (TexEpochRecordGuideSize g) (TexFixedArithFullB p b) gr y
    @texEpochMirrorRawControl p (TexFixedArithRaw b) hp hd hh hr wx=
      @texEpochMirrorRawControl p (TexFixedArithRaw b) hp hd hh hr wy →
    texFixedArithBRead hc hb hp hB hd hr wx=texFixedArithBRead hc hb hp hB hd hr wy := by
  intro gr wx wy held
  have rawGuide := congrArg (fun t=>t.2.2.2.2) held
  have raw : texPreparedChildRawB hB hp hd hr wx=texPreparedChildRawB hB hp hd hr wy := by
    exact congrArg (unitRulerOld hB) rawGuide
  have second : texFixedSecondBRead hb hp hB hd hr wx=texFixedSecondBRead hb hp hB hd hr wy := by
    unfold texFixedSecondBRead
    rw [raw]
  unfold texFixedArithBRead
  rw [second]

end TwoTapes.Physical.Preparation
