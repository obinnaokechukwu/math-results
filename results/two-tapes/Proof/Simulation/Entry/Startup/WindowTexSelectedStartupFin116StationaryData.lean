module
public import WindowTexSelectedStartupFin116DeepFields
public import WindowTexSelectedStartupFirstCountDeepRows

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual stationary lane tuple under the authored header and
return digit, independent of the deepest B ruler and record-end. -/
def texSelectedStartupStationaryData {p b : Nat}
    (hp : 0<p) (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w : Fin (TexFixedArithFullB p b)) : Fin p :=
  stationaryTaggedSlotData hp (texHeaderBody hbody (unitRulerOld hret w))

/-- The actual q0-through-corrected Fin116 controller preserves the
original stationary data tuple. This is a separate field from both
the deepest B ruler and the tagged record-end. Apply the already
verified generic row-composition theorems to the literal data read. -/
theorem texSelectedStartupFin116DataRows {r a p b : Nat}
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) :
    let T:=texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let D:=texSelectedStartupStationaryData (b:=b) hp hbody hret
    ∀ q x y,D (T q x y).writeB=D y := by
  intro T D
  let A:=fun _ : Fin (TexSelectedAllocatorFullA r a)=>(0:Fin 1)
  let aa:=ConsumedPackedA (UnitRulerB (ConsumedPackedB a))
  let bb:=UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
  let raw:=packedUnaryCount aa bb ha hinner (fun _=>false) (fun _=>false) (fun _=>false)
  let U:=texPreparedBankCountCodec hA hr hB hp hbody hret raw
  let Vraw:=texConsumedPackedOuterRulerView ha hinner (fun _=>false) (fun _=>false) (fun _=>false)
  let V:=texPreparedBankRulerView hA hr hB hp hbody hret Vraw
  let C:=texPreparedActualAFramePainter ha hinner hr hp hA hB hbody hret
  let stripe:=texPreparedChildBInnerStripePainter hs hinner hB hp hbody hret C.lowA
  let rawAB:=rulerDoubleTable (consumedPackedAB aa bb ha hinner)
  let rawBA:=rulerSwapTable (rulerDoubleTable (consumedPackedBA aa bb ha hinner))
  let ab:=texPreparedLiftSixBank hA hr hB hp hbody hret rawAB
  let ba:=texPreparedLiftSixBank hA hr hB hp hbody hret rawBA
  let old:=texOriginalFixedCarrierQ28Bank V C stripe ab ba
  let S:=texPreparedChildInnerShortCopyFields ha hA hr hb hs hinner hB hp hbody hret
  have mark (w : Fin (TexFixedArithFullB p b)) (v : Bool) : D (U.putCount w v)=D w :=
    (texPreparedChildCountStepKeepsAllReservedB (texPreparedAChildCountCodec hA hr raw) hB hp hbody hret w v).2.1
  have seed (w : Fin (TexFixedArithFullB p b)) : D (U.singleB w)=D w :=
    (texPreparedChildReplaceRawBBankFields hB hp hbody hret w
      (raw.singleB (texPreparedChildRawB hB hp hbody hret w))).2.1
  have lifted (bank : Table 6 (ConsumedPackedA aa) (ConsumedPackedB bb)) (q : Fin 6)
      (x : Fin (TexSelectedAllocatorFullA r a)) (y : Fin (TexFixedArithFullB p b)) :
      D (texPreparedLiftSixBank hA hr hB hp hbody hret bank q x y).writeB=D y := by
    let rr:=bank q (texPreparedChildRawA hA hr x) (texPreparedChildRawB hB hp hbody hret y)
    change D (if rr.writeB=texPreparedChildRawB hB hp hbody hret y then y
      else texPreparedChildReplaceRawB hB hp hbody hret y rr.writeB)=D y
    split
    · rfl
    · exact (texPreparedChildReplaceRawBBankFields hB hp hbody hret y rr.writeB).2.1
  have count:=texActualUnaryCountAdditionalObserverRowsMaterial U ab ba A D (fun _=>rfl) seed mark
    (fun q x y=>⟨rfl,lifted rawAB q x y⟩) (fun q x y=>⟨rfl,lifted rawBA q x y⟩)
  have stripeData (y : Fin (TexFixedArithFullB p b)) (lo hi : Bool) : D (stripe.stampA y lo hi)=D y :=
    (texPreparedChildPutInnerStripeFields hs hinner hB hp hbody hret y (rulerTwoBits lo hi)).2.2.2.2.2.1
  have oldRows:=texActualQ28ObserverRows V C stripe ab ba A D count (fun _ _ _=>rfl) stripeData
  have shortData (y : Fin (TexFixedArithFullB p b)) (live first last : Bool) : D (S.put y live first last)=D y := by
    change D (texPreparedChildPutInnerShortShelf hb hs hinner hB hp hbody hret y live first last)=D y
    unfold texPreparedChildPutInnerShortShelf
    exact (texPreparedChildReplaceRawBBankFields hB hp hbody hret y _).2.1
  have rows:=texActualLiteralT5ObserverRows S old A D oldRows mark shortData
  intro q x y
  exact (rows q x y).2

end TwoTapes.Physical.Preparation
