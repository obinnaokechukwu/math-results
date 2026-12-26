module
public import WindowTexActualEpochRootRecordEndSetterMaterial
public import WindowTexActualRootEpochMasterBMaterial
public import WindowTexActualEpochLaneGuideLens

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual RecordEnd author changes its own tagged bit.
The genuine held tuple, not the old raw observer including
that bit, transports the loaded logical lanes and all outer
guide data. -/
theorem texActualRootRecordEndKeepsLaneGuideMaterial {p b h k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool))
    (x y : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (held : texActualEpochRootRecordEndHeldMaterial hp hd hh hr hg x=
      texActualEpochRootRecordEndHeldMaterial hp hd hh hr hg y) :
    texActualSharedUnitLaneMaterial hp hd hh hr (texEpochRecordGuidePos hg) E x=
      texActualSharedUnitLaneMaterial hp hd hh hr (texEpochRecordGuidePos hg) E y ∧
    texEpochLaneGuideRead D hg x=texEpochLaneGuideRead D hg y :=by
  let gr:=texEpochRecordGuidePos hg
  have data : stationaryTaggedSlotData hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr x))))=
      stationaryTaggedSlotData hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr y)))) :=
    congrArg (fun q=>q.2.2.1) held
  have payload : stationarySlotPayload gr x=stationarySlotPayload gr y:=congrArg Prod.fst held
  constructor
  · funext j
    unfold texActualSharedUnitLaneMaterial
    rw [data]
  · funext j
    unfold texEpochLaneGuideRead texEpochRecordGuideRead
    rw [payload]

/-- Same genuine protected deepest B master, despite the
intentional change to the independent record terminator. -/
theorem texActualRootRecordEndKeepsMasterMaterial {base p h : Nat}
    (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (hp : 0<p)
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (x y : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (held : texActualEpochRootRecordEndHeldMaterial hp hd hh hr hg x=
      texActualEpochRootRecordEndHeldMaterial hp hd hh hr hg y) :
    texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg x=
      texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg y :=by
  let gr:=texEpochRecordGuidePos hg
  have tagOld : stationaryTaggedSlotOld hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr x)))=
      stationaryTaggedSlotOld hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr y))) :=
    congrArg (fun q=>q.2.1) held
  have rawOld : texPreparedChildRawB hB hp hd hr (stationarySlotOld gr x)=
      texPreparedChildRawB hB hp hd hr (stationarySlotOld gr y) :=by
    unfold texPreparedChildRawB texNestedGuideBody
    rw [tagOld]
  have secondOld : texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr x)=
      texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr y) :=by
    unfold texFixedSecondBRead
    dsimp only
    rw [rawOld]
  unfold texActualRootEpochMasterBReadMaterial texActualRootSelectedDeepBReadMaterial texSelectedStartupDeepB texFixedArithBRead
  rw [secondOld]

end TwoTapes.Physical.Preparation
