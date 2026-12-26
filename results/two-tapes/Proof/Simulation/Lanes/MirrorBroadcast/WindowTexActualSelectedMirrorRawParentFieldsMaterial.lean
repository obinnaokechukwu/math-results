module
public import WindowTexCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw
public import WindowTexActualSharedUnitSelectedEndpointObserverMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual nonrecord mirror raw-control tuple and outer guide
payload are enough for the original parent header, stationary
endpoint observer and recordLeft. Unlike counter oldWord, this
observer deliberately excludes the writable logical record data. -/
theorem texActualSelectedMirrorRawParentFieldsMaterial
    {a p b r : Nat}(hp:0<p)(b0:0<2*b)(hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b))(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg:0<r)
    (x y : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p (TexFixedArithRaw b))) :
    let gr:=texEpochRecordGuidePos hg
    texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr x)=texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr y) →
    stationarySlotPayload gr x=stationarySlotPayload gr y →
    texActualSharedUnitTokenMaterial hr gr x=texActualSharedUnitTokenMaterial hr gr y ∧
    texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr x))=
      texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr y)) ∧
    texActualSelectedStationaryEndpointObserveMaterial (a:=a) hp b0 hc hb hB hd hh hr hg (some (.inr x))=
      texActualSelectedStationaryEndpointObserveMaterial (a:=a) hp b0 hc hb hB hd hh hr hg (some (.inr y)) ∧
    texEpochRecordLeftRead hg x=texEpochRecordLeftRead hg y := by
  intro gr held guide
  have tokenBits : unitRulerBits (unitRulerOld hr (stationarySlotOld gr x))=
      unitRulerBits (unitRulerOld hr (stationarySlotOld gr y)) := congrArg (fun t=>t.2.1) held
  have flags : texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr x))=
      texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr y)) := congrArg (fun t=>t.2.2.1) held
  have recordEnd : stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr x))))=
      stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr y)))) := congrArg (fun t=>t.2.2.2.1) held
  have deep := texActualAllocatorMirrorRawArithmeticFactorMaterial hg hc hb hp hB hd hh hr x y held
  refine ⟨?_,flags,?_,?_⟩
  · unfold texActualSharedUnitTokenMaterial
    rw [tokenBits]
  · unfold texActualSelectedStationaryEndpointObserveMaterial
    dsimp only
    rw [deep,recordEnd]
  · unfold texEpochRecordLeftRead
    rw [guide]

end TwoTapes.Physical.Preparation
