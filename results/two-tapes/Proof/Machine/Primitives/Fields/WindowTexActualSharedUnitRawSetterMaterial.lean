module
public import WindowTexOriginalSharedRecordPut

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal selected raw record lane, using the exact original
shared lane body and an already chosen logical record equivalence.
No unavailable historical tuple numbering is assumed. -/
def texActualSharedUnitLaneMaterial {p b r k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr : 0<r)
    (E : Fin p≃(Fin k→Fin g×Bool))
    (w : Fin (r*TexOriginalSharedFrameB p b)) (j : Fin k) : Fin g×Bool :=
  E (stationaryTaggedSlotData hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr w))))) j

/-- Actual unit setter: replace only the chosen logical tuple, retain
the literal old nested raw word and stationary edge; use the same
already native full shared-record writer and outer slot packing. -/
def texActualSharedUnitPutMaterial {p b r k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr : 0<r)
    (E : Fin p≃(Fin k→Fin g×Bool))
    (w : Fin (r*TexOriginalSharedFrameB p b)) (symbols : Fin k→Fin g) (marks : Fin k→Bool) :
    Fin (r*TexOriginalSharedFrameB p b) :=
  let raw:=stationarySlotOld gr w
  let body:=unitRulerOld hd (unitRulerOld hh (unitRulerOld hr raw))
  let value:=E.symm (fun j=>(symbols j,marks j))
  stationarySlotWord (stationarySlotPayload gr w)
    (texOriginalSharedRecordPut hp hd hh hr raw value (stationaryTaggedSlotLast body))

theorem texActualSharedUnitPutFieldsMaterial {p b r k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr : 0<r)
    (E : Fin p≃(Fin k→Fin g×Bool))
    (w : Fin (r*TexOriginalSharedFrameB p b)) (symbols : Fin k→Fin g) (marks : Fin k→Bool) :
    let out:=texActualSharedUnitPutMaterial hp hd hh hr gr E w symbols marks
    let raw:=stationarySlotOld gr w
    let next:=stationarySlotOld gr out
    let body:=unitRulerOld hd (unitRulerOld hh (unitRulerOld hr raw))
    let outBody:=unitRulerOld hd (unitRulerOld hh (unitRulerOld hr next))
    (∀ j,texActualSharedUnitLaneMaterial hp hd hh hr gr E out j=(symbols j,marks j)) ∧
    stationarySlotPayload gr out=stationarySlotPayload gr w ∧
    stationaryTaggedSlotOld hp outBody=stationaryTaggedSlotOld hp body ∧
    stationaryTaggedSlotLast outBody=stationaryTaggedSlotLast body ∧
    unitRulerBits next=unitRulerBits raw ∧
    unitRulerBits (unitRulerOld hr next)=unitRulerBits (unitRulerOld hr raw) ∧
    unitRulerBits (unitRulerOld hh (unitRulerOld hr next))=
      unitRulerBits (unitRulerOld hh (unitRulerOld hr raw)) := by
  intro out raw next body outBody
  let v:=E.symm (fun j=>(symbols j,marks j))
  let updated:=texOriginalSharedRecordPut hp hd hh hr raw v (stationaryTaggedSlotLast body)
  have rawEq:next=updated:=stationarySlotOld_word gr _ _
  obtain ⟨value,caller,token,flags⟩:=texOriginalSharedRecordPutFields hp hd hh hr raw v (stationaryTaggedSlotLast body)
  have bodyEq:outBody=stationaryTaggedSlotPut hp body v (stationaryTaggedSlotLast body):=by
    change unitRulerOld hd (unitRulerOld hh (unitRulerOld hr next))=_
    rw [rawEq]
    exact value
  obtain ⟨keptRaw,data,last⟩:=stationaryTaggedSlotPutFields hp body v (stationaryTaggedSlotLast body)
  refine ⟨?_,stationarySlotPayload_word gr _ _,?_,?_,?_,?_,?_⟩
  · intro j
    change E (stationaryTaggedSlotData hp outBody) j=(symbols j,marks j)
    rw [bodyEq,data]
    exact congrFun (E.apply_symm_apply _) j
  · rw [bodyEq]
    exact keptRaw
  · rw [bodyEq]
    exact last
  · rw [rawEq]
    exact caller
  · rw [rawEq]
    exact token
  · rw [rawEq]
    exact flags

/-- This observer records every unchanged original nested field
and outer payload of the selected raw carrier. The mutable logical
tuple alone is excluded. -/
def texActualSharedUnitStationaryObserverMaterial {p b r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr : 0<r)
    (w : Fin (r*TexOriginalSharedFrameB p b)) :=
  let raw:=stationarySlotOld gr w
  let body:=unitRulerOld hd (unitRulerOld hh (unitRulerOld hr raw))
  (stationarySlotPayload gr w,stationaryTaggedSlotOld hp body,stationaryTaggedSlotLast body,
    unitRulerBits raw,unitRulerBits (unitRulerOld hr raw),unitRulerBits (unitRulerOld hh (unitRulerOld hr raw)))

/-- Literal original header-token coordinate, not the logical head
mark of any lane. -/
def texActualSharedUnitTokenMaterial {p b r : Nat}
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr : 0<r)
    (w : Fin (r*TexOriginalSharedFrameB p b)) : Bool :=
  decide (unitRulerBits (unitRulerOld hr (stationarySlotOld gr w))=(1:Fin 4))

/-- Actual per-word setter lens and all independent raw stationary
fields and original token survive, exactly the local I4 unit
writer obligations. A caller must use the literal same E and
selected physical reader; no guessed old numerical enumeration. -/
theorem texActualSharedUnitPutLensAndObserverMaterial {p b r k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr : 0<r)
    (E : Fin p≃(Fin k→Fin g×Bool))
    (w : Fin (r*TexOriginalSharedFrameB p b)) (sy : Fin k→Fin g) (mk : Fin k→Bool) :
    let out:=texActualSharedUnitPutMaterial hp hd hh hr gr E w sy mk
    (∀ j,(texActualSharedUnitLaneMaterial hp hd hh hr gr E out j).1=sy j ∧
      (texActualSharedUnitLaneMaterial hp hd hh hr gr E out j).2=mk j) ∧
    texActualSharedUnitTokenMaterial hr gr out=texActualSharedUnitTokenMaterial hr gr w ∧
    texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr out=
      texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr w := by
  intro out
  obtain ⟨reads,payload,kept,last,caller,token,flags⟩:=
    texActualSharedUnitPutFieldsMaterial hp hd hh hr gr E w sy mk
  refine ⟨(fun j=>⟨congrArg Prod.fst (reads j),congrArg Prod.snd (reads j)⟩),?_,?_⟩
  · change decide (unitRulerBits (unitRulerOld hr (stationarySlotOld gr out))=(1:Fin 4))=
      decide (unitRulerBits (unitRulerOld hr (stationarySlotOld gr w))=(1:Fin 4))
    rw [token]
  · unfold texActualSharedUnitStationaryObserverMaterial
    dsimp only
    rw [payload,kept,last,caller,token,flags]

end TwoTapes.Physical.Preparation
