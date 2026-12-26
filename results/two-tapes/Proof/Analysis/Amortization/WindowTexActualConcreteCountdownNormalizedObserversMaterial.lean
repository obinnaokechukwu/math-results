module
public import WindowTexCanonicalActualCountdownLens

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual normalized countdown scratch word determines the
physical arithmetic digit, both delimiters, the original Bp/short
observers and independent raw mirror/guide fields. The selected
scratch mark alone is excluded; other logical lanes and every glyph
remain exactly recoverable from that normalized word. -/
theorem texActualConcreteCountdownNormalizedObserversMaterial {p b k gamma r:Nat}
    (kp:0<k)(hg:0<r)(b0:0<2*b)(hc:0<TexFixedArithBase b)(hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p)(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E:Fin p≃TexOriginalLogicalRecord k gamma)
    (x y:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)) :
    let B:=TexEpochRecordGuideSize r*TexFixedArithFullB p b
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
    let G:=texCanonicalActualCountdownLens kp hg b0 hc hb hp hB hd hh hr E
    let guide:=fun w:Fin B=>decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr w=1)
    let loB:=fun w:Fin B=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let hiB:=fun w:Fin B=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let word:=fun w:Fin B=>fun j=>texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr w) j
    G.oldWord x=G.oldWord y →
    F.digit x=F.digit y ∧ F.lo x=F.lo y ∧ F.hi x=F.hi y ∧ guide x=guide y ∧
    texEpochRecordLeftRead hg x=texEpochRecordLeftRead hg y ∧ stationarySlotPayload gr x=stationarySlotPayload gr y ∧
    loB x=loB y ∧ hiB x=hiB y ∧
    texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr x)=texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr y) ∧
    (word x ⟨0,kp⟩).1=(word y ⟨0,kp⟩).1 ∧
    (∀ j≠(⟨0,kp⟩:Fin k),word x j=word y j) := by
  intro B gr F G guide loB hiB word held
  obtain ⟨_,_,_,digit,lo,hi,bp,left,payload,shortLo,shortHi,raw,_⟩:=
    texCanonicalActualCountdownLensFields kp hg b0 hc hb hp hB hd hh hr E
  have carry {α:Type} (obs:Fin B → α) (normal:∀ w,obs (G.oldWord w)=obs w):obs x=obs y:=
    (normal x).symm.trans ((congrArg obs held).trans (normal y))
  have mirrorNorm(w:Fin B):texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (G.oldWord w))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr w):=raw w false
  have glyphNorm(w:Fin B):(word (G.oldWord w) ⟨0,kp⟩).1=(word w ⟨0,kp⟩).1:=by
    have h:=texOriginalActualCountdownPutFields hp hd hh hr hg E ⟨0,kp⟩ w false
    have glyph:=congrArg (fun z:Fin gamma×Bool=>z.1) h.1
    exact glyph
  have otherNorm(j:Fin k)(hj:j≠⟨0,kp⟩)(w:Fin B):word (G.oldWord w) j=word w j:=
    (texOriginalActualCountdownPutFields hp hd hh hr hg E ⟨0,kp⟩ w false).2.1 j hj
  refine ⟨carry F.digit digit,carry F.lo lo,carry F.hi hi,carry guide bp,
    carry (texEpochRecordLeftRead hg) left,carry (stationarySlotPayload gr) payload,
    carry loB shortLo,carry hiB shortHi,?_,?_,?_⟩
  · exact carry (fun w=>texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr w)) mirrorNorm
  · exact carry (fun w=>(word w ⟨0,kp⟩).1) glyphNorm
  · intro j hj
    exact carry (fun w=>word w j) (otherNorm j hj)

end TwoTapes.Physical.Preparation
