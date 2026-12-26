module
public import WindowTexActualMirrorTerminalConsumeRowsMaterial
public import WindowTexActualSelectedFirstStageBReadMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual selected stage's high/short B readers factor
through the original raw word. Consuming the temporary stamped
outer marker does not change any of those physical readers. -/
theorem texActualSelectedCleanFirstStageConsumeReadersMaterial {b p k g : Nat}
    (D : (Fin (k+1)→Bool)≃Fin g) (hg : 0<g)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) :
    let gr:=texEpochRecordGuidePos hg
    let F:=texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr
    let G:=texActualOuterGuideSlotCounterLens gr F
    let shortB:=fun (w : Fin (TexEpochRecordGuideSize g*(8*(2*(p*(4*(4*(4*(4*(2*b)))))))))) =>
      stationarySlotOld (h:=4) (by decide : 0<2)
        (stationarySlotPayload (h:=2*(p*(4*(4*(4*(4*(2*b))))))) (by decide : 0<8)
          (stationarySlotOld (h:=8*(2*(p*(4*(4*(4*(4*(2*b)))))))) gr w))
    ∀ w,
      G.hi (texEpochTemporaryMirrorConsumeMaterial D hg w)=G.hi w ∧
      rulerLowBit (shortB (G.oldWord (texEpochTemporaryMirrorConsumeMaterial D hg w)))=
        rulerLowBit (shortB (G.oldWord w)) ∧
      rulerHighBit (shortB (G.oldWord (texEpochTemporaryMirrorConsumeMaterial D hg w)))=
        rulerHighBit (shortB (G.oldWord w)) := by
  intro gr F G shortB w
  let y:=texEpochTemporaryMirrorConsumeMaterial D hg w
  have raw : stationarySlotOld gr y=stationarySlotOld gr w :=
    (texEpochTemporaryMirrorConsumeFieldsMaterial D hg w).2.2.2.1
  have high : G.hi y=G.hi w := by
    change F.hi (stationarySlotOld gr y)=F.hi (stationarySlotOld gr w)
    rw [raw]
  have keepY : shortB (G.oldWord y)=unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr y)) :=
    texActualSelectedFirstStageBRead h0 hc hb hp hB hd hr gr y
  have keepW : shortB (G.oldWord w)=unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)) :=
    texActualSelectedFirstStageBRead h0 hc hb hp hB hd hr gr w
  have pair : shortB (G.oldWord y)=shortB (G.oldWord w) := by
    rw [keepY,keepW,raw]
  exact ⟨high,congrArg rulerLowBit pair,congrArg rulerHighBit pair⟩

end TwoTapes.Physical.Preparation
