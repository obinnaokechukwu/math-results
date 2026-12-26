module
public import WindowTexFixedAllocatorBEnriched
public import WindowTexActualOuterGuideSlotCounterLens
public import WindowTexOriginalSharedFrameCarrierMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The genuine fixed outer guide allocator old-word carries the
actual independent second B short-ruler bits inside its eight-valued
view, even while the unary counter is updated. -/
theorem texActualSelectedFirstStageBRead {p b r : Nat}
    (b0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b) (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (gr : 0<r)
    (w : Fin (r*TexOriginalSharedFrameB p (TexFixedArithRaw b))) :
    let F:=texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr
    let G:=texActualOuterGuideSlotCounterLens gr F
    let small:=stationarySlotPayload (by decide : 0<8) (stationarySlotOld gr (G.oldWord w))
    stationarySlotOld (by decide : 0<2) small=
      unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)) := by
  intro F G small
  have outer:stationarySlotOld gr (G.oldWord w)=F.oldWord (stationarySlotOld gr w):=
    (texActualOuterGuideSlotCounterLensReadback gr F w).2
  have inner:stationarySlotPayload (by decide : 0<8) (F.oldWord (stationarySlotOld gr w))=
      (texFixedActualArithAllocatorLens b0 hc hb hp hB hd hr).oldWord (stationarySlotOld gr w):=
    (texFixedAllocatorLensWithAncestorsReads b0 hc hb hp hB hd hr (stationarySlotOld gr w)).1
  have smallEq : small=stationarySlotPayload (by decide : 0<8) (F.oldWord (stationarySlotOld gr w)) :=
    congrArg (stationarySlotPayload (p:=8) (by decide : 0<8)) outer
  rw [smallEq,inner]
  exact (texFixedActualAllocatorDecodesBpAndSecondRuler b0 hc hb hp hB hd hr (stationarySlotOld gr w)).2

end TwoTapes.Physical.Preparation
