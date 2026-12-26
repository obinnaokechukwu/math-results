module
public import WindowTexActualFirstReturnBRecordReadsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual whole-tuple write into the original retained parent
record on the selected physical carrier. The same genuine unit
setter preserves outer guide, independent old body and recordEnd;
only the E-decoded logical tuple changes. -/
def texActualFirstReturnTuplePutMaterial {p b r k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr : 0<r)
    (E : Fin p≃(Fin k→Fin g×Bool))
    (w : Fin (r*TexOriginalSharedFrameB p b)) (value : Fin p) :
    Fin (r*TexOriginalSharedFrameB p b) :=
  texActualSharedUnitPutMaterial hp hd hh hr gr E w
    (fun j=>(E value j).1) (fun j=>(E value j).2)

theorem texActualFirstReturnTuplePutFieldsMaterial {p b r k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr : 0<r)
    (E : Fin p≃(Fin k→Fin g×Bool))
    (w : Fin (r*TexOriginalSharedFrameB p b)) (value : Fin p) :
    let out:=texActualFirstReturnTuplePutMaterial hp hd hh hr gr E w value
    texActualFirstReturnBDataMaterial hp hd hh hr gr out=value ∧
    texActualFirstReturnBEndMaterial hd hh hr gr out=texActualFirstReturnBEndMaterial hd hh hr gr w ∧
    stationarySlotPayload gr out=stationarySlotPayload gr w ∧
    texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr out=
      texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr w := by
  intro out
  have raw:=texActualSharedUnitPutFieldsMaterial hp hd hh hr gr E w
    (fun j=>(E value j).1) (fun j=>(E value j).2)
  have held:=texActualSharedUnitPutLensAndObserverMaterial hp hd hh hr gr E w
    (fun j=>(E value j).1) (fun j=>(E value j).2)
  refine ⟨?_,raw.2.2.2.1,raw.2.1,held.2.2⟩
  apply E.injective
  funext j
  rw [texActualFirstReturnBDataLaneMaterial]
  exact (raw.1 j).trans (Prod.eta _)

end TwoTapes.Physical.Preparation
