module
public import WindowTexActualChildI1AndReturnFromPaidFirstDirect

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual twice-protected nested child B interface. The returned
control digit lives outside the installed token/header, the deposited
payload and endpoint, and the guide digit. Underlying count mutations
are projected exactly, not turned into new per-depth fields. -/
theorem texPreparedChildCountStepKeepsAllReservedB
    {a b pa pb p : Nat} (U : UnaryCountCodec a b pa pb)
    (hb : 0<b) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB b)))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (w : Fin (UnitRulerB (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))))) (v : Bool) :
    let C := texReturnProtectedCountCodec hret
      (texHeaderUnaryCountCodec (texNestedChildCountCodec U hb hp) hbody)
    let oldHeader := unitRulerOld hret w
    let oldBody := texHeaderBody hbody oldHeader
    let new := C.putCount w v
    let newHeader := unitRulerOld hret new
    let newBody := texHeaderBody hbody newHeader
    texNestedGuideBody hb hp newBody=U.putCount (texNestedGuideBody hb hp oldBody) v ∧
    stationaryTaggedSlotData hp newBody=stationaryTaggedSlotData hp oldBody ∧
    stationaryTaggedSlotLast newBody=stationaryTaggedSlotLast oldBody ∧
    unitRulerBits (stationaryTaggedSlotOld hp newBody)=unitRulerBits (stationaryTaggedSlotOld hp oldBody) ∧
    texHeaderFlags hbody newHeader=texHeaderFlags hbody oldHeader ∧
    unitRulerBits newHeader=unitRulerBits oldHeader ∧ unitRulerBits new=unitRulerBits w := by
  intro C oldHeader oldBody new newHeader newBody
  let raw := U.putCount (texNestedGuideBody hb hp oldBody) v
  let nested := texNestedReplaceRawBody hb hp oldBody raw
  let changed := texHeaderReplaceBody hbody oldHeader nested
  have htop : newHeader=changed := (unitRulerPackFields hret changed (unitRulerBits w)).1
  have topBits : unitRulerBits new=unitRulerBits w := (unitRulerPackFields hret changed (unitRulerBits w)).2
  obtain ⟨under,headerFlags,headerToken⟩ := texHeaderReplaceBodyFields hbody oldHeader nested
  have hbody' : newBody=nested := (congrArg (texHeaderBody hbody) htop).trans under
  obtain ⟨rawExact,data,endpoint,guide⟩ := texNestedReplaceRawBodyFields hb hp oldBody raw
  refine ⟨?_,?_,?_,?_,?_,?_,topBits⟩
  · rw [hbody']; exact rawExact
  · rw [hbody']; exact data
  · rw [hbody']; exact endpoint
  · rw [hbody']; exact guide
  · rw [htop]; exact headerFlags
  · rw [htop]; exact headerToken

end TwoTapes.Physical.Preparation
