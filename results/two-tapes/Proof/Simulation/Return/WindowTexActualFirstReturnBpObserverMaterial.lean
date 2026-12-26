module
public import WindowTexActualFirstReturnTuplePutMaterial
public import WindowTexRefinedActualFullBpPut

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual retained Bp field is an independent old raw digit,
not the returned logical mark or recordEnd. Its preservation follows
from the selected tuple setter's genuine old-body observer. -/
theorem texActualFirstReturnBpOfStationaryObserverMaterial {b p h : Nat}
    (hg : 0<h) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (x y : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (held : texActualSharedUnitStationaryObserverMaterial hp hd hh hr (texEpochRecordGuidePos hg) x=
      texActualSharedUnitStationaryObserverMaterial hp hd hh hr (texEpochRecordGuidePos hg) y) :
    texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr x=
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr y := by
  let gr:=texEpochRecordGuidePos hg
  have old:=congrArg (fun v=>v.2.1) held
  have raw : texPreparedChildRawB hB hp hd hr (stationarySlotOld gr x)=
      texPreparedChildRawB hB hp hd hr (stationarySlotOld gr y) :=
    congrArg (unitRulerOld hB) old
  unfold texRefinedActualFullBpRead texFixedArithBRead texFixedSecondBRead
  rw [raw]

end TwoTapes.Physical.Preparation
