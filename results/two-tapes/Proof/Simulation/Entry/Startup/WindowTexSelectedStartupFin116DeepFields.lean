module
public import WindowTexSelectedStartupQ28DeepFields
public import WindowTexSelectedStartupLiteralT5ProtectedRows
public import WindowTexFixedActualOriginalPrepared116Material

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The exact currently selected physical Fin116 q0-through-corrected
table preserves deepest A/B and independently tagged recordEnd
at every physical write and every paid prefix. No later measured
state or equality of historical encoders is assumed. -/
theorem texSelectedStartupFin116DeepEveryPrefix {r a p b : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (c : Configuration 116 (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b)) (t : Nat) :
    let T:=texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let A:=texSelectedStartupDeepA ha0 hN hw ha hA hr
    let B:=texSelectedStartupDeepB h0 hc hb hp hB hbody hret
    let E:=fun w : Fin (TexFixedArithFullB p b)=>stationaryTaggedSlotLast (texHeaderBody hbody (unitRulerOld hret w))
    (∀ q x y,A (T q x y).writeA=A x ∧ B (T q x y).writeB=B y) ∧
    (∀ q x y,A (T q x y).writeA=A x ∧ E (T q x y).writeB=E y) ∧
    (∀ z,A ((run T c t).tapeA z)=A (c.tapeA z)) ∧
    (∀ z,B ((run T c t).tapeB z)=B (c.tapeB z)) ∧
    (∀ z,E ((run T c t).tapeB z)=E (c.tapeB z)) := by
  intro T A B E
  let aa:=ConsumedPackedA (UnitRulerB (ConsumedPackedB a))
  let bb:=UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
  let raw:=packedUnaryCount aa bb ha hinner (fun _=>false) (fun _=>false) (fun _=>false)
  let U:=texPreparedBankCountCodec hA hr hB hp hbody hret raw
  let Vraw:=texConsumedPackedOuterRulerView ha hinner (fun _=>false) (fun _=>false) (fun _=>false)
  let V:=texPreparedBankRulerView hA hr hB hp hbody hret Vraw
  let C:=texPreparedActualAFramePainter ha hinner hr hp hA hB hbody hret
  let D:=texPreparedChildBInnerStripePainter hs hinner hB hp hbody hret C.lowA
  let ab:=texPreparedLiftSixBank hA hr hB hp hbody hret (rulerDoubleTable (consumedPackedAB aa bb ha hinner))
  let ba:=texPreparedLiftSixBank hA hr hB hp hbody hret (rulerSwapTable (rulerDoubleTable (consumedPackedBA aa bb ha hinner)))
  let old:=texOriginalFixedCarrierQ28Bank V C D ab ba
  let S:=texPreparedChildInnerShortCopyFields ha hA hr hb hs hinner hB hp hbody hret
  obtain ⟨oldDeep,oldEnd,_,_,_⟩:=
    texSelectedStartupQ28DeepEveryPrefix ha0 hN hw ha hA hr h0 hc hb hs hinner hp hB hbody hret
      (phaseSpliceView (0:Fin 29) c) 0
  obtain ⟨_,mark,_⟩:=texSelectedStartupFirstCountDeepFields ha0 hN hw ha hA hr h0 hc hb hinner hp hB hbody hret
  have shortDeep : ∀ y live first last,B (S.put y live first last)=B y := fun y l f e=>
    (texSelectedStartupShortShelfDeepFields h0 hc hb hs hinner hp hB hbody hret y l f e).1
  have shortEnd : ∀ y live first last,E (S.put y live first last)=E y := fun y l f e=>
    (texSelectedStartupShortShelfDeepFields h0 hc hb hs hinner hp hB hbody hret y l f e).2
  have bRows : ∀ q x y,A (T q x y).writeA=A x ∧ B (T q x y).writeB=B y :=
    texActualLiteralT5ObserverRows S old A B oldDeep (fun y v=>(mark y v).1) shortDeep
  have eRows : ∀ q x y,A (T q x y).writeA=A x ∧ E (T q x y).writeB=E y :=
    texActualLiteralT5ObserverRows S old A E oldEnd (fun y v=>(mark y v).2) shortEnd
  have actual:=texActualObserverRowsEveryPrefixMaterial T A B bRows c t
  have ends:=texActualObserverRowsEveryPrefixMaterial T A E eRows c t
  exact ⟨bRows,eRows,actual.1,actual.2,ends.2⟩

end TwoTapes.Physical.Preparation
