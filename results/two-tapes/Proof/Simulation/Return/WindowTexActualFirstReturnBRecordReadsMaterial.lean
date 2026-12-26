module
public import WindowTexActualSharedUnitSelectedEndpointObserverMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal packed B data and independent recordEnd used by the
actual returned source stage. It reads the same record body as
the genuine unit setter and virtual lane observers. -/
def texActualFirstReturnBRecordBodyMaterial {p b r : Nat}
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr : 0<r)
    (w : Fin (r*TexOriginalSharedFrameB p b)) : Fin (2*(p*(UnitRulerB b))) :=
  unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr w)))

def texActualFirstReturnBDataMaterial {p b r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr : 0<r)
    (w : Fin (r*TexOriginalSharedFrameB p b)) : Fin p :=
  stationaryTaggedSlotData hp (texActualFirstReturnBRecordBodyMaterial hd hh hr gr w)

def texActualFirstReturnBEndMaterial {p b r : Nat}
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr : 0<r)
    (w : Fin (r*TexOriginalSharedFrameB p b)) : Fin 2 :=
  stationaryTaggedSlotLast (texActualFirstReturnBRecordBodyMaterial hd hh hr gr w)

theorem texActualFirstReturnBDataLaneMaterial {p b r k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr : 0<r)
    (E : Fin p≃(Fin k→Fin g×Bool)) (w : Fin (r*TexOriginalSharedFrameB p b)) (j : Fin k) :
    E (texActualFirstReturnBDataMaterial hp hd hh hr gr w) j=texActualSharedUnitLaneMaterial hp hd hh hr gr E w j := rfl

/-- A genuine recursive endpoint equality preserves the very same
independent recordEnd used by the returned-copy stopping row.
The deepest original B word is not confused with the endpoint. -/
theorem texActualFirstReturnBEndOfSelectedObserverMaterial {a p b r : Nat}
    (hp : 0<p) (b0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg : 0<r)
    (x y : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (held : texActualSelectedStationaryEndpointObserveMaterial (a:=a) hp b0 hc hb hB hd hh hr hg (some (.inr x))=
      texActualSelectedStationaryEndpointObserveMaterial (a:=a) hp b0 hc hb hB hd hh hr hg (some (.inr y))) :
    texActualFirstReturnBEndMaterial hd hh hr (texEpochRecordGuidePos hg) x=
      texActualFirstReturnBEndMaterial hd hh hr (texEpochRecordGuidePos hg) y := by
  have observer := congrArg (Option.map Prod.snd) held
  exact Option.some.inj observer

end TwoTapes.Physical.Preparation
