module
public import WindowTexRefinedActualFullBpPut
public import WindowTexRefinedActualBpGuidePutSharedBody

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The independent actual B fields needed at the first ingress:
outer record/guide payload, original header observation, corrected
short shelf, selected second-ruler and arithmetic ruler bits, and
the literal logical record data/last/shared old B ruler. The mutable
dedicated Bp bit is intentionally not in this observation. -/
def texActualBpIngressProtectedFieldsMaterial {b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) :=
  let gr:=texEpochRecordGuidePos hg
  let v:=stationarySlotOld gr w
  let rd:=texFixedArithBRead hc hb hp hB hbody hret v
  let second:=texFixedSecondBRead hb hp hB hbody hret v
  let body:=texHeaderBody hbody (unitRulerOld hret v)
  (stationarySlotPayload gr w,
    texRefinedActualLocalHeaderObservation hbody hret v,
    texRefinedActualShortShelfObservation hb hp hB hbody hret v,
    unitRulerBits second,
    unitRulerBits (consumedPackedInner hc second),
    unitRulerBits rd,
    unitRulerBits (consumedPackedInner h0 rd),
    stationarySlotOld (by decide : 0<2) (consumedPackedKeepB h0 rd),
    stationaryTaggedSlotData hp body,stationaryTaggedSlotLast body,
    unitRulerBits (stationaryTaggedSlotOld hp body))

/-- Each genuine physical dedicated Bp write preserves the entire
protected ingress observation, by the exact chosen raw setters, not
by guessing the contents of the scanned word. -/
theorem texActualBpIngressProtectedPutMaterial {b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) (tag : Fin 2) :
    let observe:=texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hbody hret
    let put:=texRefinedActualFullBpPut hg h0 hc hb hp hB hbody hret w tag
    observe put=observe w := by
  intro observe put
  let gr:=texEpochRecordGuidePos hg
  let old:=stationarySlotOld gr w
  let new:=texRefinedActualBpGuidePut h0 hc hb hp hB hbody hret old tag
  let rd:=texFixedArithBRead hc hb hp hB hbody hret
  let second:=texFixedSecondBRead hb hp hB hbody hret
  let body:=fun v=>texHeaderBody hbody (unitRulerOld hret v)
  have inner : stationarySlotOld gr put=new :=
    stationarySlotOld_word gr _ _
  have outer : stationarySlotPayload gr put=stationarySlotPayload gr w :=
    (texRefinedActualFullBpPutFields hg h0 hc hb hp hB hbody hret w tag).2.1
  obtain ⟨_,deep,rawBits,rawInner,secBits,secInner,shelf,header⟩:=
    texRefinedActualBpGuidePutFields h0 hc hb hp hB hbody hret old tag
  obtain ⟨data,recordLast,sharedBits⟩:=
    texRefinedActualBpGuidePutHoldsSharedBody h0 hc hb hp hB hbody hret old tag
  change
    (stationarySlotPayload gr put,
      texRefinedActualLocalHeaderObservation hbody hret (stationarySlotOld gr put),
      texRefinedActualShortShelfObservation hb hp hB hbody hret (stationarySlotOld gr put),
      unitRulerBits (second (stationarySlotOld gr put)),
      unitRulerBits (consumedPackedInner hc (second (stationarySlotOld gr put))),
      unitRulerBits (rd (stationarySlotOld gr put)),
      unitRulerBits (consumedPackedInner h0 (rd (stationarySlotOld gr put))),
      stationarySlotOld (by decide : 0<2) (consumedPackedKeepB h0 (rd (stationarySlotOld gr put))),
      stationaryTaggedSlotData hp (body (stationarySlotOld gr put)),
      stationaryTaggedSlotLast (body (stationarySlotOld gr put)),
      unitRulerBits (stationaryTaggedSlotOld hp (body (stationarySlotOld gr put)))) =
    (stationarySlotPayload gr w,texRefinedActualLocalHeaderObservation hbody hret old,
      texRefinedActualShortShelfObservation hb hp hB hbody hret old,
      unitRulerBits (second old),unitRulerBits (consumedPackedInner hc (second old)),
      unitRulerBits (rd old),unitRulerBits (consumedPackedInner h0 (rd old)),
      stationarySlotOld (by decide : 0<2) (consumedPackedKeepB h0 (rd old)),
      stationaryTaggedSlotData hp (body old),stationaryTaggedSlotLast (body old),
      unitRulerBits (stationaryTaggedSlotOld hp (body old)))
  rw [outer,inner]
  change stationarySlotOld (by decide : 0<2) (consumedPackedKeepB h0 (rd new))=
    stationarySlotOld (by decide : 0<2) (consumedPackedKeepB h0 (rd old)) at deep
  change unitRulerBits (rd new)=unitRulerBits (rd old) at rawBits
  change unitRulerBits (consumedPackedInner h0 (rd new))=
    unitRulerBits (consumedPackedInner h0 (rd old)) at rawInner
  change unitRulerBits (second new)=unitRulerBits (second old) at secBits
  change unitRulerBits (consumedPackedInner hc (second new))=
    unitRulerBits (consumedPackedInner hc (second old)) at secInner
  change texRefinedActualShortShelfObservation hb hp hB hbody hret new=
    texRefinedActualShortShelfObservation hb hp hB hbody hret old at shelf
  change texRefinedActualLocalHeaderObservation hbody hret new=
    texRefinedActualLocalHeaderObservation hbody hret old at header
  change stationaryTaggedSlotData hp (body new)=stationaryTaggedSlotData hp (body old) at data
  change stationaryTaggedSlotLast (body new)=stationaryTaggedSlotLast (body old) at recordLast
  change unitRulerBits (stationaryTaggedSlotOld hp (body new))=
    unitRulerBits (stationaryTaggedSlotOld hp (body old)) at sharedBits
  rw [header,shelf,secBits,secInner,rawBits,rawInner,deep,data,recordLast,sharedBits]

end TwoTapes.Physical.Preparation
