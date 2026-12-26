module
public import WindowTexOriginalActualCountdownLens
public import WindowTexCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual duplicate ordinal scratch uses the already existing
selected logical mark on the independent parent arithmetic stripe.
The exact original countdown lens is instantiated with the native
allocator's true F, not an assumed disjoint arbitrary lens. -/
def texCanonicalActualCountdownLens {p b k gamma r:Nat}
    (kp:0<k)(hg:0<r)(b0:0<2*b)(hc:0<TexFixedArithBase b)(hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p)(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E:Fin p≃TexOriginalLogicalRecord k gamma):
    TexSlotCounterLens (TexEpochRecordGuideSize r*TexFixedArithFullB p b) (TexEpochRecordGuideSize r*TexFixedArithFullB p b):=
  let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
  texOriginalActualCountdownLens hp hd hh hr hg E ⟨0,kp⟩ F
    (fun x y eq=>(texCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw hg b0 hc hb hp hB hd hh hr x y eq).2.1)
    (fun x y eq=>(texCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw hg b0 hc hb hp hB hd hh hr x y eq).2.2.1)

/-- All concrete factor hypotheses of the actual measured countdown
and stopped moving writeback. The normalized old word changes only
the true one selected scratch mark; actual arithmetic digit, both
rulers, Bp/right guide, record-left and full outer guide are retained. -/
theorem texCanonicalActualCountdownLensFields {p b k gamma r:Nat}
    (kp:0<k)(hg:0<r)(b0:0<2*b)(hc:0<TexFixedArithBase b)(hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p)(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E:Fin p≃TexOriginalLogicalRecord k gamma):
    let B:=TexEpochRecordGuideSize r*TexFixedArithFullB p b
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
    let G:=texCanonicalActualCountdownLens kp hg b0 hc hb hp hB hd hh hr E
    let guide:=fun w:Fin B=>decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr w=1)
    let loB:=fun w:Fin B=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let hiB:=fun w:Fin B=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    (∀w,G.lo w=F.lo w)∧(∀w,G.hi w=F.hi w)∧
    (∀w v,F.digit (G.put w v)=F.digit w)∧
    (∀w,F.digit (G.oldWord w)=F.digit w)∧(∀w,F.lo (G.oldWord w)=F.lo w)∧(∀w,F.hi (G.oldWord w)=F.hi w)∧
    (∀w,guide (G.oldWord w)=guide w)∧
    (∀w,texEpochRecordLeftRead hg (G.oldWord w)=texEpochRecordLeftRead hg w)∧
    (∀w,stationarySlotPayload gr (G.oldWord w)=stationarySlotPayload gr w)∧
    (∀w,loB (G.oldWord w)=loB w)∧(∀w,hiB (G.oldWord w)=hiB w)∧
    (∀w v,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (G.put w v))=
        texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr w))∧
    (∀w v,stationarySlotPayload gr (G.put w v)=stationarySlotPayload gr w):= by
  intro B gr F G guide loB hiB
  have raw (w:Fin B)(v:Bool):texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (G.put w v))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr w):=
    (texOriginalActualCountdownPutFields hp hd hh hr hg E ⟨0,kp⟩ w v).2.2.1
  have outer (w:Fin B)(v:Bool):stationarySlotPayload gr (G.put w v)=stationarySlotPayload gr w:=
    (texOriginalActualCountdownPutFields hp hd hh hr hg E ⟨0,kp⟩ w v).2.2.2
  have normalize(w:Fin B):G.oldWord w=G.put w false:=rfl
  have counter (w:Fin B)(v:Bool):F.digit (G.put w v)=F.digit w∧
      F.lo (G.put w v)=F.lo w∧F.hi (G.put w v)=F.hi w∧
      texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr (G.put w v)=texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr w:=
    texCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw hg b0 hc hb hp hB hd hh hr (G.put w v) w (raw w v)
  have second (w:Fin B)(v:Bool):
      texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr (G.put w v))=
      texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w):= by
    have inner:=congrArg (fun t=>t.2.2.2.2) (raw w v)
    have held:=congrArg (unitRulerOld hB) inner
    unfold texFixedSecondBRead
    rw [show texPreparedChildRawB hB hp hd hr (stationarySlotOld gr (G.put w v))=
      texPreparedChildRawB hB hp hd hr (stationarySlotOld gr w) from held]
  refine ⟨fun _=>rfl,fun _=>rfl,fun w v=>(counter w v).1,?_,?_,?_,?_,?_,?_,?_,?_,raw,outer⟩
  · intro w; rw [normalize]; exact (counter w false).1
  · intro w; rw [normalize]; exact (counter w false).2.1
  · intro w; rw [normalize]; exact (counter w false).2.2.1
  · intro w
    rw [normalize]
    exact congrArg (fun t=>decide (t=1)) (counter w false).2.2.2
  · intro w
    rw [normalize]
    unfold texEpochRecordLeftRead
    rw [outer]
  · intro w; rw [normalize]; exact outer w false
  · intro w
    rw [normalize]
    exact congrArg (fun t=>rulerLowBit (unitRulerBits t)) (second w false)
  · intro w
    rw [normalize]
    exact congrArg (fun t=>rulerHighBit (unitRulerBits t)) (second w false)
end TwoTapes.Physical.Preparation
