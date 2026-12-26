module
public import WindowTexTwoTapeOriginalPhysicalWorkAdapter
public import WindowTexActualSharedUnitRawSetterMaterial
public import WindowTexFixedArithBReserve
public import WindowTexActualEpochRecordLeftGuideLens

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal original selected stationary endpoint observer: deep
original B row and record edge only; not the temporary scratch
planes. The adjacent recordLeft endpoint law is separate. -/
def texActualSelectedStationaryEndpointObserveMaterial
    {a p b r:Nat}(hp:0<p)(b0:0<2*b)(hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b))(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg:0<r)
    (w:Option (TexTwoTapeOriginalWord a (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p (TexFixedArithRaw b)))):Option (Fin b×Fin 2):=
  match w with
  | some (.inr x)=>some
      (stationarySlotOld (by decide:0<2) (consumedPackedKeepB b0
        (texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) x))),
       stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
        (stationarySlotOld (texEpochRecordGuidePos hg) x)))))
  | _=>none


/-- The actual raw unit write preserves that exact original selected
endpoint observer and the independent physical recordLeft. Both
are derived from the true raw setter fields and the genuine
native selected deepest B projection. -/
theorem texActualSharedUnitPutSelectedEndpointFieldsMaterial
    {a p b r k g : Nat}
    (hp : 0<p) (b0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*UnitRulerB (TexFixedArithRaw b)))
    (hh : 0<UnitRulerB (2*(p*UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*UnitRulerB (TexFixedArithRaw b)))) (hg : 0<r)
    (E : Fin p≃(Fin k→Fin g×Bool))
    (w : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (sy : Fin k→Fin g) (mk : Fin k→Bool) :
    let gr:=texEpochRecordGuidePos hg
    let out:=texActualSharedUnitPutMaterial hp hd hh hr gr E w sy mk
    let observe:=texActualSelectedStationaryEndpointObserveMaterial (a:=a) hp b0 hc hb hB hd hh hr hg
    observe (some (.inr out))=observe (some (.inr w)) ∧ texEpochRecordLeftRead hg out=texEpochRecordLeftRead hg w := by
  intro gr out observe
  obtain ⟨_reads,payload,oldEq,endEq,_caller,_token,_flags⟩:=
    texActualSharedUnitPutFieldsMaterial hp hd hh hr gr E w sy mk
  have rawEq : texPreparedChildRawB hB hp hd hr (stationarySlotOld gr out)=
      texPreparedChildRawB hB hp hd hr (stationarySlotOld gr w) := by
    unfold texPreparedChildRawB texNestedGuideBody texHeaderBody
    rw [oldEq]
  have deepEq : texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld gr out)=
      texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld gr w) := by
    unfold texFixedArithBRead texFixedSecondBRead
    rw [rawEq]
  constructor
  · unfold observe texActualSelectedStationaryEndpointObserveMaterial
    dsimp only
    rw [deepEq,endEq]
  · unfold texEpochRecordLeftRead
    rw [payload]

end TwoTapes.Physical.Preparation
