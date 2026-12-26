module
public import WindowTexActualRootSelectedDeepBReplaceMaterial
public import WindowTexPreparedLiftSixBank

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- All raw child-header, caller, token and stationary data/end
fields independent of the underlying physical B arith/scratch.
An actual master-ruler write changes none of this tuple. -/
def texActualRootDeepBRecordObserverMaterial {b p : Nat} (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w : Fin (TexFixedArithFullB p b)) :=
  let h:=unitRulerOld hr w
  let body:=texHeaderBody hd h
  (stationaryTaggedSlotData hp body,stationaryTaggedSlotLast body,
    unitRulerBits (stationaryTaggedSlotOld hp body),texHeaderFlags hd h,unitRulerBits h,unitRulerBits w)

theorem texActualRootDeepBRecordObserverArithReplaceMaterial {b p : Nat}
    (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w : Fin (TexFixedArithFullB p b)) (digit : Fin (TexFixedArithBase b)) :
    texActualRootDeepBRecordObserverMaterial hp hd hr (texFixedArithBReplace hc hb hp hB hd hr w digit)=
      texActualRootDeepBRecordObserverMaterial hp hd hr w :=by
  let second:=texFixedSecondBRead hb hp hB hd hr w
  let innerSecond:=consumedPackedInner hc second
  let changed:=unitRulerPack (consumedInnerPositive _ hc)
    (unitRulerPack hc digit (unitRulerBits innerSecond)) (unitRulerBits second)
  let old:=texPreparedChildRawB hB hp hd hr w
  let hs:=unaryShortShelfInnerPositive _ (unaryShortShelfInnerPositive _ hb)
  let hn:=consumedInnerPositive _ hs
  let inner:=consumedPackedInner hn old
  let stripe:=consumedPackedKeepB hn old
  let shelf:=unitRulerOld hs stripe
  let nextShelf:=unaryShortShelfReplace hb shelf changed
  let next:=unitRulerPack hs nextShelf (unitRulerBits stripe)
  let raw:=unitRulerPack (consumedInnerPositive _ hn) (unitRulerPack hn next (unitRulerBits inner)) (unitRulerBits old)
  have eq : texFixedArithBReplace hc hb hp hB hd hr w digit=texPreparedChildReplaceRawB hB hp hd hr w raw:=rfl
  rw [eq]
  have f:=texPreparedChildReplaceRawBBankFields hB hp hd hr w raw
  unfold texActualRootDeepBRecordObserverMaterial
  dsimp only
  rw [f.2.1,f.2.2.1,f.2.2.2.1,f.2.2.2.2.1,f.2.2.2.2.2.1,f.2.2.2.2.2.2]

theorem texActualRootDeepBReplaceKeepsRecordObserverMaterial {b p h : Nat}
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<h) (w : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (v : Fin b) :
    let gr:=texEpochRecordGuidePos hg
    let out:=texActualRootSelectedDeepBReplaceMaterial h0 hc hb hp hB hd hr hg w v
    texActualRootDeepBRecordObserverMaterial hp hd hr (stationarySlotOld gr out)=
      texActualRootDeepBRecordObserverMaterial hp hd hr (stationarySlotOld gr w) :=by
  intro gr out
  let raw:=stationarySlotOld gr w
  let arith:=texFixedArithBRead hc hb hp hB hd hr raw
  let mid:=consumedPackedInner h0 arith
  let old:=consumedPackedKeepB h0 arith
  let body:=stationarySlotWord (stationarySlotPayload (by decide : 0<2) old) v
  let digit:=unitRulerPack (consumedInnerPositive _ h0) (unitRulerPack h0 body (unitRulerBits mid)) (unitRulerBits arith)
  have eq : stationarySlotOld gr out=texFixedArithBReplace hc hb hp hB hd hr raw digit:=
    stationarySlotOld_word gr _ _
  rw [eq]
  exact texActualRootDeepBRecordObserverArithReplaceMaterial hc hb hp hB hd hr raw digit

end TwoTapes.Physical.Preparation
