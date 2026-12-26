module
public import WindowTexSelectedStartupDeepCountFields
public import WindowTexActualEpochRecordLeftGuideLens

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The true deepest B coordinate which the selected recursive
frame already protects. Epoch length is subsequently encoded
in this once chosen base word, not any recursive short ruler,
header, arithmetic or allocator scratch plane. -/
def texActualRootSelectedDeepBReadMaterial {b p h : Nat}
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg : 0<h)
    (w : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) : Fin b :=
  texSelectedStartupDeepB h0 hc hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) w)

def texActualRootSelectedDeepBReplaceMaterial {b p h : Nat}
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg : 0<h)
    (w : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (v : Fin b) :
    Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b) :=
  let gr:=texEpochRecordGuidePos hg
  let raw:=stationarySlotOld gr w
  let arith:=texFixedArithBRead hc hb hp hB hd hr raw
  let mid:=consumedPackedInner h0 arith
  let old:=consumedPackedKeepB h0 arith
  let body:=stationarySlotWord (stationarySlotPayload (by decide : 0<2) old) v
  let digit:=unitRulerPack (consumedInnerPositive _ h0)
    (unitRulerPack h0 body (unitRulerBits mid)) (unitRulerBits arith)
  stationarySlotWord (stationarySlotPayload gr w) (texFixedArithBReplace hc hb hp hB hd hr raw digit)

theorem texActualRootSelectedDeepBReplaceFieldsMaterial {b p h : Nat}
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg : 0<h)
    (w : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (v : Fin b) :
    let gr:=texEpochRecordGuidePos hg
    let out:=texActualRootSelectedDeepBReplaceMaterial h0 hc hb hp hB hd hr hg w v
    let raw:=stationarySlotOld gr w
    let new:=stationarySlotOld gr out
    let P:=texFixedArithBRead hc hb hp hB hd hr
    let S:=texFixedSecondBRead hb hp hB hd hr
    let shelf:=texFixedSecondFirstShortShelf hb hp hB hd hr
    texActualRootSelectedDeepBReadMaterial h0 hc hb hp hB hd hr hg out=v ∧
    stationarySlotPayload gr out=stationarySlotPayload gr w ∧
    stationarySlotPayload (by decide : 0<2) (consumedPackedKeepB h0 (P new))=
      stationarySlotPayload (by decide : 0<2) (consumedPackedKeepB h0 (P raw)) ∧
    unitRulerBits (P new)=unitRulerBits (P raw) ∧
    unitRulerBits (consumedPackedInner h0 (P new))=unitRulerBits (consumedPackedInner h0 (P raw)) ∧
    unitRulerBits (S new)=unitRulerBits (S raw) ∧
    unitRulerBits (consumedPackedInner hc (S new))=unitRulerBits (consumedPackedInner hc (S raw)) ∧
    unaryShortShelfActive hb (shelf new)=unaryShortShelfActive hb (shelf raw) ∧
    unaryShortShelfFirst (shelf new)=unaryShortShelfFirst (shelf raw) ∧
    unaryShortShelfLast (shelf new)=unaryShortShelfLast (shelf raw) :=by
  intro gr out raw new P S shelf
  let arith:=P raw
  let mid:=consumedPackedInner h0 arith
  let old:=consumedPackedKeepB h0 arith
  let body:=stationarySlotWord (stationarySlotPayload (by decide : 0<2) old) v
  let nextMid:=unitRulerPack h0 body (unitRulerBits mid)
  let digit:=unitRulerPack (consumedInnerPositive _ h0) nextMid (unitRulerBits arith)
  let changed:=texFixedArithBReplace hc hb hp hB hd hr raw digit
  have rawEq : new=changed:=stationarySlotOld_word gr _ _
  have payload : stationarySlotPayload gr out=stationarySlotPayload gr w:=stationarySlotPayload_word gr _ _
  have f:=texFixedArithBReplaceReadAndHoldsRuler hc hb hp hB hd hr raw digit
  have actual : P changed=digit:=f.1
  have midEq : consumedPackedInner h0 digit=nextMid:=(unitRulerPackFields (consumedInnerPositive _ h0) nextMid (unitRulerBits arith)).1
  have bodyEq : consumedPackedKeepB h0 digit=body:=by
    change unitRulerOld h0 (consumedPackedInner h0 digit)=body
    rw [midEq]
    exact (unitRulerPackFields h0 body (unitRulerBits mid)).1
  have arithBits : unitRulerBits digit=unitRulerBits arith:=(unitRulerPackFields (consumedInnerPositive _ h0) nextMid (unitRulerBits arith)).2
  have midBits : unitRulerBits nextMid=unitRulerBits mid:=(unitRulerPackFields h0 body (unitRulerBits mid)).2
  have read : texActualRootSelectedDeepBReadMaterial h0 hc hb hp hB hd hr hg out=v:=by
    change stationarySlotOld (by decide : 0<2) (consumedPackedKeepB h0 (P new))=v
    rw [rawEq,actual,bodyEq]
    exact stationarySlotOld_word (by decide : 0<2) _ _
  rw [rawEq,actual,bodyEq,arithBits,midEq,midBits]
  exact ⟨read,payload,stationarySlotPayload_word (by decide : 0<2) _ _,rfl,rfl,
    f.2.1,f.2.2.1,f.2.2.2.1,f.2.2.2.2.1,f.2.2.2.2.2⟩

end TwoTapes.Physical.Preparation
