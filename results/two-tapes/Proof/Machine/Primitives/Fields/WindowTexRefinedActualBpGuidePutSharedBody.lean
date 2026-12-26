module
public import WindowTexRefinedActualBpGuidePut

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual dedicated Bp inner write retains the original decoded
stationary logical record payload, record-last bit and shared
old B ruler tag. These are distinct from Bp and its outer guide. -/
theorem texRefinedActualBpGuidePutHoldsSharedBody {b p : Nat}
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w : Fin (TexFixedArithFullB p b)) (tag : Fin 2) :
    let out:=texRefinedActualBpGuidePut h0 hc hb hp hB hbody hret w tag
    let old:=texHeaderBody hbody (unitRulerOld hret w)
    let new:=texHeaderBody hbody (unitRulerOld hret out)
    stationaryTaggedSlotData hp new=stationaryTaggedSlotData hp old ∧
    stationaryTaggedSlotLast new=stationaryTaggedSlotLast old ∧
    unitRulerBits (stationaryTaggedSlotOld hp new)=unitRulerBits (stationaryTaggedSlotOld hp old) := by
  intro out old new
  have raw : ∃ t : Fin (TexFixedArithRaw b),
      out=texPreparedChildReplaceRawB hB hp hbody hret w t := by
    unfold out texRefinedActualBpGuidePut texFixedArithBReplace texFixedSecondBReplace
    exact ⟨_,rfl⟩
  obtain ⟨t,eq⟩ := raw
  obtain ⟨_,data,last,tags,_,_,_⟩ := texPreparedChildReplaceRawBBankFields hB hp hbody hret w t
  change stationaryTaggedSlotData hp (texHeaderBody hbody (unitRulerOld hret out))=stationaryTaggedSlotData hp old ∧
    stationaryTaggedSlotLast (texHeaderBody hbody (unitRulerOld hret out))=stationaryTaggedSlotLast old ∧
    unitRulerBits (stationaryTaggedSlotOld hp (texHeaderBody hbody (unitRulerOld hret out)))=
      unitRulerBits (stationaryTaggedSlotOld hp old)
  rw [eq]
  exact ⟨data,last,tags⟩

end TwoTapes.Physical.Preparation
