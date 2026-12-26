module
public import WindowTexActualFirstReturnTuplePutMaterial
public import WindowTexActualSuccessShiftMirrorRawControlMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original header token and two-bit first/last digit. This observer
does not contain the temporary outer guide or mutable data tuple. -/
def texActualHeaderDigitObserveMaterial {p b r:Nat}
    (hd:0<2*(p*(UnitRulerB b)))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr:0<r)
    (w:Fin (r*TexOriginalSharedFrameB p b)) : Bool×Fin 4 :=
  (texActualSharedUnitTokenMaterial hr gr w,texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w)))

theorem texActualHeaderDigitRawFactorMaterial {p b r:Nat}
    (hd:0<2*(p*(UnitRulerB b)))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr:0<r)
    (x y:Fin (r*TexOriginalSharedFrameB p b))
    (held:stationarySlotOld gr x=stationarySlotOld gr y) :
    texActualHeaderDigitObserveMaterial hd hr gr x=texActualHeaderDigitObserveMaterial hd hr gr y :=by
  unfold texActualHeaderDigitObserveMaterial texActualSharedUnitTokenMaterial
  rw [held]

theorem texActualHeaderDigitTupleFactorMaterial {p b r k g:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr:0<r)
    (E:Fin p≃(Fin k → Fin g×Bool)) (w:Fin (r*TexOriginalSharedFrameB p b)) (v:Fin p) :
    texActualHeaderDigitObserveMaterial hd hr gr (texActualFirstReturnTuplePutMaterial hp hd hh hr gr E w v)=
      texActualHeaderDigitObserveMaterial hd hr gr w :=by
  have held:=(texActualFirstReturnTuplePutFieldsMaterial hp hd hh hr gr E w v).2.2.2
  have token:=congrArg (fun x=>x.2.2.2.2.1) held
  have flags:=congrArg (fun x=>x.2.2.2.2.2) held
  unfold texActualHeaderDigitObserveMaterial texActualSharedUnitTokenMaterial
  exact Prod.ext (congrArg (fun d:Fin 4=>decide (d=1)) token) flags

/-- A raw mirror-control observer independently retains the same
header digit even when a temporary outer guide is authored. -/
theorem texActualHeaderDigitMirrorControlFactorMaterial {p b r:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr:0<r)
    (x y:Fin (r*TexOriginalSharedFrameB p b))
    (held:texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr x)=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr y)) :
    texActualHeaderDigitObserveMaterial hd hr gr x=texActualHeaderDigitObserveMaterial hd hr gr y :=by
  have token:=congrArg (fun x=>x.2.1) held
  have flags:=congrArg (fun x=>x.2.2.1) held
  unfold texActualHeaderDigitObserveMaterial texActualSharedUnitTokenMaterial
  exact Prod.ext (congrArg (fun d:Fin 4=>decide (d=1)) token) flags

end TwoTapes.Physical.Preparation
