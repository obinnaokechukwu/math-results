module
public import WindowTexActualSuccessShiftMirrorRawControlMaterial
public import WindowTexFixedAllocatorBEnriched
public import WindowTexActualOuterGuideSlotCounterLens
public import WindowTexRefinedActualFullBpPut

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual nonrecord mirrored raw control determines independent
selected short ruler, first corrected shelf and parent header-last
fields (not the overwritten logical lane tuple). -/
theorem texActualMirrorRawShortShelfHeaderFactorMaterial
    {p b g : Nat} (hg : 0<g)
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
    texFixedSecondBRead hb hp hB hd hr wx=texFixedSecondBRead hb hp hB hd hr wy ∧
    texFixedSecondFirstShortShelf hb hp hB hd hr wx=texFixedSecondFirstShortShelf hb hp hB hd hr wy ∧
    (texChildHeaderPackedWriter hd).last (unitRulerOld hr wx)=(texChildHeaderPackedWriter hd).last (unitRulerOld hr wy) := by
  intro gr wx wy held
  have rawGuide := congrArg (fun t=>t.2.2.2.2) held
  have raw : texPreparedChildRawB hB hp hd hr wx=texPreparedChildRawB hB hp hd hr wy := by
    exact congrArg (unitRulerOld hB) rawGuide
  have second : texFixedSecondBRead hb hp hB hd hr wx=texFixedSecondBRead hb hp hB hd hr wy := by
    unfold texFixedSecondBRead
    rw [raw]
  refine ⟨second,?_,?_⟩
  · unfold texFixedSecondFirstShortShelf
    rw [raw]
  · have headerFlags:texHeaderFlags hd (unitRulerOld hr wx)=texHeaderFlags hd (unitRulerOld hr wy):=
      congrArg (fun t=>t.2.2.1) held
    exact congrArg rulerHighBit headerFlags

end TwoTapes.Physical.Preparation
