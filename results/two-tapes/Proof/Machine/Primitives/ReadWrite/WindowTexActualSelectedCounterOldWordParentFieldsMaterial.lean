module
public import WindowTexActualSelectedAllocatorProtectedFields
public import WindowTexActualOuterGuideSlotCounterLens
public import WindowTexActualSharedUnitSelectedEndpointObserverMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual chosen outer-guide arithmetic counter oldWord
preserves all original parent header bits, deep stationary endpoint,
and independent recordLeft. Counter digits may change, but these
exact fields follow by native oldWord readback, not by assuming the
entire B word is unchanged. -/
theorem texActualSelectedCounterOldWordParentFieldsMaterial
    {a p b r : Nat}(hp:0<p)(b0:0<2*b)(hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b))(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg:0<r)
    (x y : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p (TexFixedArithRaw b))) :
    let gr:=texEpochRecordGuidePos hg
    let F:=texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr
    let G:=texActualOuterGuideSlotCounterLens gr F
    G.oldWord x=G.oldWord y →
    texActualSharedUnitTokenMaterial hr gr x=texActualSharedUnitTokenMaterial hr gr y ∧
    texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr x))=
      texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr y)) ∧
    texActualSelectedStationaryEndpointObserveMaterial (a:=a) hp b0 hc hb hB hd hh hr hg (some (.inr x))=
      texActualSelectedStationaryEndpointObserveMaterial (a:=a) hp b0 hc hb hB hd hh hr hg (some (.inr y)) ∧
    texEpochRecordLeftRead hg x=texEpochRecordLeftRead hg y := by
  intro gr F G held
  obtain ⟨guideX,rawX⟩:=texActualOuterGuideSlotCounterLensReadback gr F x
  obtain ⟨guideY,rawY⟩:=texActualOuterGuideSlotCounterLensReadback gr F y
  have rawHeld : F.oldWord (stationarySlotOld gr x)=F.oldWord (stationarySlotOld gr y) :=
    rawX.symm.trans ((congrArg (stationarySlotOld gr) held).trans rawY)
  have guideHeld : stationarySlotPayload gr x=stationarySlotPayload gr y :=
    guideX.symm.trans ((congrArg (stationarySlotPayload gr) held).trans guideY)
  obtain ⟨recordEnd,_data,_guide,flags,bits,_outer,deep,_short⟩:=
    texActualSelectedAllocatorProtectedBFields b0 hc hb hp hB hd hr (stationarySlotOld gr x) (stationarySlotOld gr y) rawHeld
  refine ⟨?_,flags,?_,?_⟩
  · unfold texActualSharedUnitTokenMaterial
    rw [bits]
  · unfold texActualSelectedStationaryEndpointObserveMaterial
    dsimp only
    have oldEnd : stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr x))))=
        stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr y)))) := recordEnd
    rw [deep,oldEnd]
  · unfold texEpochRecordLeftRead
    rw [guideHeld]

end TwoTapes.Physical.Preparation
