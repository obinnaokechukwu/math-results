module
public import WindowTexActualAllocatorMirrorRawArithmeticFactorMaterial
public import WindowTexFixedAllocatorBEnriched
public import WindowTexActualOuterGuideSlotCounterLens
public import WindowTexRefinedActualFullBpPut

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual original arithmetic digit/delimiters and Bp guide
factor through exactly the nonrecord raw control already protected
by the actual selected mirror/countdown writer. No whole oldWord
invariance is required (it contains the writable logical record).
Both use the same deepest prepared physical B raw letter. -/
theorem texCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw
    {p b g : Nat} (hg : 0<g)
    (b0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (x y : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) :
    let gr:=texEpochRecordGuidePos hg
    let F:=@texActualOuterGuideSlotCounterLens (TexEpochRecordGuideSize g) (TexFixedArithFullB p b) _ gr (@texFixedAllocatorLensWithAncestors b p b0 hc hb hp hB hd hr)
    let guide:=@texRefinedActualFullBpRead b p g hg b0 hc hb hp hB hd hr
    @texEpochMirrorRawControl p (TexFixedArithRaw b) hp hd hh hr (@stationarySlotOld (TexEpochRecordGuideSize g) (TexFixedArithFullB p b) gr x)=
      @texEpochMirrorRawControl p (TexFixedArithRaw b) hp hd hh hr (@stationarySlotOld (TexEpochRecordGuideSize g) (TexFixedArithFullB p b) gr y) →
    F.digit x=F.digit y ∧ F.lo x=F.lo y ∧ F.hi x=F.hi y ∧ guide x=guide y := by
  intro gr F guide held
  let wx := @stationarySlotOld (TexEpochRecordGuideSize g) (TexFixedArithFullB p b) gr x
  let wy := @stationarySlotOld (TexEpochRecordGuideSize g) (TexFixedArithFullB p b) gr y
  let ax := texFixedArithBRead hc hb hp hB hd hr wx
  let ay := texFixedArithBRead hc hb hp hB hd hr wy
  have arith : ax=ay := texActualAllocatorMirrorRawArithmeticFactorMaterial hg hc hb hp hB hd hh hr x y held
  let D := @texDedicatedSlotCounterLens (2*b) b0
  refine ⟨?_,?_,?_,?_⟩
  · change D.digit ax=D.digit ay
    exact congrArg D.digit arith
  · change D.lo ax=D.lo ay
    exact congrArg D.lo arith
  · change D.hi ax=D.hi ay
    exact congrArg D.hi arith
  · change stationarySlotPayload (by decide : 0<2) (consumedPackedKeepB b0 ax)=
      stationarySlotPayload (by decide : 0<2) (consumedPackedKeepB b0 ay)
    exact congrArg (fun w=>stationarySlotPayload (by decide : 0<2) (consumedPackedKeepB b0 w)) arith

end TwoTapes.Physical.Preparation
