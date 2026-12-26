module
public import WindowTexRefinedActualBpGuidePutSharedBody
public import WindowTexActualEpochRecordLeftGuideLens

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual dedicated inner Bp author lifted through the single
already-fixed outer record/guide factor. Its entire independent
outer payload is preserved by the same physical scanned write. -/
def texRefinedActualFullBpPut {b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) (tag : Fin 2) :
    Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b) :=
  stationarySlotWord (stationarySlotPayload (texEpochRecordGuidePos hg) w)
    (texRefinedActualBpGuidePut h0 hc hb hp hB hbody hret
      (stationarySlotOld (texEpochRecordGuidePos hg) w) tag)

def texRefinedActualFullBpRead {b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) : Fin 2 :=
  stationarySlotPayload (by decide : 0<2)
    (consumedPackedKeepB h0 (texFixedArithBRead hc hb hp hB hbody hret
      (stationarySlotOld (texEpochRecordGuidePos hg) w)))

theorem texRefinedActualFullBpPutFields {b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) (tag : Fin 2) :
    let out:=texRefinedActualFullBpPut hg h0 hc hb hp hB hbody hret w tag
    let old:=stationarySlotOld (texEpochRecordGuidePos hg) w
    let new:=stationarySlotOld (texEpochRecordGuidePos hg) out
    texRefinedActualFullBpRead hg h0 hc hb hp hB hbody hret out=tag ∧
    stationarySlotPayload (texEpochRecordGuidePos hg) out=stationarySlotPayload (texEpochRecordGuidePos hg) w ∧
    texRefinedActualLocalHeaderObservation hbody hret new=texRefinedActualLocalHeaderObservation hbody hret old ∧
    texRefinedActualShortShelfObservation hb hp hB hbody hret new=texRefinedActualShortShelfObservation hb hp hB hbody hret old := by
  intro out old new
  have readback : new=texRefinedActualBpGuidePut h0 hc hb hp hB hbody hret old tag :=
    stationarySlotOld_word (texEpochRecordGuidePos hg) _ _
  have held:=texRefinedActualBpGuidePutFields h0 hc hb hp hB hbody hret old tag
  refine ⟨?_,stationarySlotPayload_word (texEpochRecordGuidePos hg) _ _,?_,?_⟩
  · change stationarySlotPayload (by decide : 0<2)
      (consumedPackedKeepB h0 (texFixedArithBRead hc hb hp hB hbody hret new))=tag
    rw [readback]
    exact held.1
  · rw [readback]
    exact held.2.2.2.2.2.2.2
  · rw [readback]
    exact held.2.2.2.2.2.2.1

end TwoTapes.Physical.Preparation
