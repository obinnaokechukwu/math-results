module
public import WindowTexActualBpIngressProtectedFieldsMaterial
public import WindowTexCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The true physical arithmetic digit, low and high are three
independent projections of the complete paid Bp protected tuple.
The mutable Bp guide is not used. -/
theorem texActualBpProtectedCounterFieldsMaterial {p b h : Nat}
    (hg : 0<h) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (x y : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (held : texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr x=
      texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr y) :
    let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    F.digit x=F.digit y ∧ F.lo x=F.lo y ∧ F.hi x=F.hi y :=by
  intro F
  let gr:=texEpochRecordGuidePos hg
  let rd:=fun w=>texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld gr w)
  have bits : unitRulerBits (rd x)=unitRulerBits (rd y):=
    congrArg (fun v=>v.2.2.2.2.2.1) held
  have inside : unitRulerBits (consumedPackedInner h0 (rd x))=
      unitRulerBits (consumedPackedInner h0 (rd y)):=
    congrArg (fun v=>v.2.2.2.2.2.2.1) held
  exact ⟨congrArg rulerLowBit inside,congrArg rulerLowBit bits,congrArg rulerHighBit bits⟩

/-- Actual arithmetic field custody when only the independent
outer physical guide digits differ. -/
theorem texActualCounterFieldsOfOldWordMaterial {p b h : Nat}
    (hg : 0<h) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (x y : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (held : stationarySlotOld (texEpochRecordGuidePos hg) x=stationarySlotOld (texEpochRecordGuidePos hg) y) :
    let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    F.digit x=F.digit y ∧ F.lo x=F.lo y ∧ F.hi x=F.hi y :=by
  intro F
  let gr:=texEpochRecordGuidePos hg
  let inner:=texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr
  let wx:=stationarySlotOld gr x
  let wy:=stationarySlotOld gr y
  have oldEq : wx=wy:=held
  refine ⟨?_,?_,?_⟩
  · change inner.digit wx=inner.digit wy
    rw [oldEq]
  · change inner.lo wx=inner.lo wy
    rw [oldEq]
  · change inner.hi wx=inner.hi wy
    rw [oldEq]

end TwoTapes.Physical.Preparation
