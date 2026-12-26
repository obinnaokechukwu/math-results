module
public import WindowTexSelectedStartupFirstCountDeepRows
public import WindowTexSelectedStartupHeaderCountFieldsMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexSelectedStartupQ28DeepFields
public import WindowTexSelectedStartupFin116DeepFields
public import WindowTexSelectedStartupFin146DeepFields
public import WindowTexSelectedStartupSecondCountHeaderRowsMaterial
public import WindowTexSelectedStartupExpandedWidthDeepFields
public import WindowTexRefinedActualBpObservationMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal current selected row and prefix observer proof, now for the
complete original header flags and independent token digit. All actual
row cases and physical writes are the authentic native source. No
new execution or immutable scratch premise is introduced. -/
theorem texSelectedPreparedLiftRawRowHeaderReadbackMaterial {a b r p : Nat}
    (hA : 0<ConsumedPackedA a) (hr : 0<r) (hb : 0<b) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB b)))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (T : Table 6 (ConsumedPackedA a) b) (q : Fin 6)
    (x : Fin (TexPreparedChildA r a)) (y : Fin (TexPreparedChildB p b)) :
    let a:=texPreparedChildRawA hA hr x
    let b:=texPreparedChildRawB hb hp hbody hret y
    let raw:=T q a b
    let row:=texPreparedLiftSixBank hA hr hb hp hbody hret T q x y
    texPreparedChildRawA hA hr row.writeA=raw.writeA ∧
    texPreparedChildRawB hb hp hbody hret row.writeB=raw.writeB ∧
    texSelectedStartupHeaderDigitsMaterial hbody hret row.writeB=
      texSelectedStartupHeaderDigitsMaterial hbody hret y := by
  intro a' b' raw row
  have aeq : row.writeA=(if raw.writeA=a' then x else texPreparedChildReplaceRawA hA hr x raw.writeA) := rfl
  have beq : row.writeB=(if raw.writeB=b' then y else texPreparedChildReplaceRawB hb hp hbody hret y raw.writeB) := rfl
  constructor
  · rw [aeq]
    by_cases same : raw.writeA=a'
    · rw [ite_eq_left same]
      exact same.symm
    · rw [ite_eq_right same]
      exact (texPreparedChildReplaceRawAFields hA hr x _).1
  · rw [beq]
    by_cases same : raw.writeB=b'
    · rw [ite_eq_left same]
      exact ⟨same.symm,rfl⟩
    · rw [ite_eq_right same]
      have fields:=texPreparedChildReplaceRawBBankFields hb hp hbody hret y raw.writeB
      exact ⟨fields.1,congrArg₂ (unitRulerPack (by decide : 0<4)) fields.2.2.2.2.1 fields.2.2.2.2.2.1⟩

/-- Actual chosen AB and BA first-count banks keep the two deepest
permanent words, and the independently nested recordEnd. The two raw
ruler banks are literally those selected in the real startup table. -/
theorem texSelectedStartupFirstCountBankHeaderRowsMaterial {r a p b : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) :
    let aa:=ConsumedPackedA (UnitRulerB (ConsumedPackedB a))
    let bb:=UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    let ab:=rulerDoubleTable (consumedPackedAB aa bb ha hinner)
    let ba:=rulerSwapTable (rulerDoubleTable (consumedPackedBA aa bb ha hinner))
    let A:=texSelectedStartupDeepA ha0 hN hw ha hA hr
    let B:=texSelectedStartupDeepB h0 hc hb hp hB hbody hret
    let E:=fun w : Fin (TexFixedArithFullB p b)=>texSelectedStartupHeaderDigitsMaterial hbody hret w
    ∀ (onA : Bool) q x y,
      let T:=if onA then ab else ba
      let row:=texPreparedLiftSixBank hA hr hB hp hbody hret T q x y
      A row.writeA=A x ∧ B row.writeB=B y ∧ E row.writeB=E y := by
  intro aa bb ab ba A B E onA q x y T row
  let a':=texPreparedChildRawA hA hr x
  let b':=texPreparedChildRawB hB hp hbody hret y
  let raw:=T q a' b'
  obtain ⟨readA,readB,recordEnd⟩ := texSelectedPreparedLiftRawRowHeaderReadbackMaterial hA hr hB hp hbody hret T q x y
  have rawA : unitRulerOld ha raw.writeA=unitRulerOld ha a' := by
    cases onA
    · have h:=rulerDoubleTableProtectedRows (consumedPackedBA aa bb ha hinner) q b' a'
      exact h.2
    · have h:=rulerDoubleTableProtectedRows (consumedPackedAB aa bb ha hinner) q a' b'
      exact congrArg (unitRulerOld ha) h.1
  have rawB : consumedPackedKeepB hinner raw.writeB=consumedPackedKeepB hinner b' := by
    cases onA
    · have h:=rulerDoubleTableProtectedRows (consumedPackedBA aa bb ha hinner) q b' a'
      exact congrArg (consumedPackedKeepB hinner) h.1
    · have h:=rulerDoubleTableProtectedRows (consumedPackedAB aa bb ha hinner) q a' b'
      exact (consumedPackedABFactors ha hinner _ _ h.2).1
  have aSame : unitRulerOld ha (texPreparedChildRawA hA hr row.writeA)=unitRulerOld ha a' := by
    rw [show texPreparedChildRawA hA hr row.writeA=raw.writeA from readA]
    exact rawA
  have bSame : consumedPackedKeepB hinner (texPreparedChildRawB hB hp hbody hret row.writeB)=
      consumedPackedKeepB hinner b' := by
    rw [show texPreparedChildRawB hB hp hbody hret row.writeB=raw.writeB from readB]
    exact rawB
  refine ⟨?_,texSelectedStartupDeepBOfFirstRawKeep h0 hc hb hinner hp hB hbody hret _ _ bSame,recordEnd⟩
  exact congrArg (fun v=>consumedPackedKeepB ha0 (unitRulerOld hN (unitRulerOld hw v))) aSame

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal current selected row and prefix observer proof, now for the
complete original header flags and independent token digit. All actual
row cases and physical writes are the authentic native source. No
new execution or immutable scratch premise is introduced. -/
theorem texSelectedStartupQ28HeaderEveryPrefixMaterial {r a p b : Nat}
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
    (c : Configuration 29 (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b)) (t : Nat) :
    let aa:=ConsumedPackedA (UnitRulerB (ConsumedPackedB a))
    let bb:=UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    let Vraw:=texConsumedPackedOuterRulerView ha hinner (fun _=>false) (fun _=>false) (fun _=>false)
    let V:=texPreparedBankRulerView hA hr hB hp hbody hret Vraw
    let C:=texPreparedActualAFramePainter ha hinner hr hp hA hB hbody hret
    let D:=texPreparedChildBInnerStripePainter hs hinner hB hp hbody hret C.lowA
    let ab:=texPreparedLiftSixBank hA hr hB hp hbody hret (rulerDoubleTable (consumedPackedAB aa bb ha hinner))
    let ba:=texPreparedLiftSixBank hA hr hB hp hbody hret (rulerSwapTable (rulerDoubleTable (consumedPackedBA aa bb ha hinner)))
    let T:=texOriginalFixedCarrierQ28Bank V C D ab ba
    let A:=texSelectedStartupDeepA ha0 hN hw ha hA hr
    let B:=texSelectedStartupDeepB h0 hc hb hp hB hbody hret
    let E:=fun w : Fin (TexFixedArithFullB p b)=>texSelectedStartupHeaderDigitsMaterial hbody hret w
    (∀ q x y,A (T q x y).writeA=A x ∧ B (T q x y).writeB=B y) ∧
    (∀ q x y,A (T q x y).writeA=A x ∧ E (T q x y).writeB=E y) ∧
    (∀ z,A ((run T c t).tapeA z)=A (c.tapeA z)) ∧
    (∀ z,B ((run T c t).tapeB z)=B (c.tapeB z)) ∧
    (∀ z,E ((run T c t).tapeB z)=E (c.tapeB z)) := by
  intro aa bb Vraw V C D ab ba T A B E
  let raw:=packedUnaryCount aa bb ha hinner (fun _=>false) (fun _=>false) (fun _=>false)
  let U:=texPreparedBankCountCodec hA hr hB hp hbody hret raw
  obtain ⟨seedA,markB,seedB⟩:=texSelectedStartupFirstCountHeaderFieldsMaterial ha0 hN hw ha hA hr h0 hc hb hinner hp hB hbody hret
  have pairRows:=texSelectedStartupFirstCountBankHeaderRowsMaterial ha0 hN hw ha hA hr h0 hc hb hinner hp hB hbody hret
  have aRows : ∀ q x y,A (unaryCountTable U ab ba q x y).writeA=A x ∧ B (unaryCountTable U ab ba q x y).writeB=B y :=
    texActualUnaryCountAdditionalObserverRowsMaterial U ab ba A B seedA
      (fun y=>(seedB y).1) (fun y v=>(markB y v).1)
      (fun q x y=>⟨(pairRows true q x y).1,(pairRows true q x y).2.1⟩)
      (fun q x y=>⟨(pairRows false q x y).1,(pairRows false q x y).2.1⟩)
  have eRows : ∀ q x y,A (unaryCountTable U ab ba q x y).writeA=A x ∧ E (unaryCountTable U ab ba q x y).writeB=E y :=
    texActualUnaryCountAdditionalObserverRowsMaterial U ab ba A E seedA
      (fun y=>(seedB y).2) (fun y v=>(markB y v).2)
      (fun q x y=>⟨(pairRows true q x y).1,(pairRows true q x y).2.2⟩)
      (fun q x y=>⟨(pairRows false q x y).1,(pairRows false q x y).2.2⟩)
  have stampA (x : Fin (TexSelectedAllocatorFullA r a)) (lo hi : Bool) : A (C.stampA x lo hi)=A x :=
    congrArg (fun v=>consumedPackedKeepB ha0 (unitRulerOld hN (unitRulerOld hw v))) (C.wroteKeep x lo hi)
  have stampB (y : Fin (TexFixedArithFullB p b)) (lo hi : Bool) : B (D.stampA y lo hi)=B y := by
    have h:=(texPreparedChildPutInnerStripeFields hs hinner hB hp hbody hret y (rulerTwoBits lo hi)).2.1
    exact congrArg (fun v=>stationarySlotOld (by decide : 0<2)
      (consumedPackedKeepB h0 (consumedPackedKeepB hc (unaryShortShelfOld hb v)))) h
  have stampE (y : Fin (TexFixedArithFullB p b)) (lo hi : Bool) : E (D.stampA y lo hi)=E y := by
    have fields:=texPreparedChildPutInnerStripeFields hs hinner hB hp hbody hret y (rulerTwoBits lo hi)
    exact congrArg₂ (unitRulerPack (by decide : 0<4)) fields.2.2.2.2.2.2.2.2.1 fields.2.2.2.2.2.2.2.2.2.1
  have deepRows:=texActualQ28ObserverRows V C D ab ba A B aRows stampA stampB
  have endRows:=texActualQ28ObserverRows V C D ab ba A E eRows stampA stampE
  have deep:=texActualObserverRowsEveryPrefixMaterial T A B deepRows c t
  have ends:=texActualObserverRowsEveryPrefixMaterial T A E endRows c t
  exact ⟨deepRows,endRows,deep.1,deep.2,ends.2⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal current selected row and prefix observer proof, now for the
complete original header flags and independent token digit. All actual
row cases and physical writes are the authentic native source. No
new execution or immutable scratch premise is introduced. -/
theorem texSelectedStartupFin116HeaderEveryPrefixMaterial {r a p b : Nat}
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
    let E:=fun w : Fin (TexFixedArithFullB p b)=>texSelectedStartupHeaderDigitsMaterial hbody hret w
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
    texSelectedStartupQ28HeaderEveryPrefixMaterial ha0 hN hw ha hA hr h0 hc hb hs hinner hp hB hbody hret
      (phaseSpliceView (0:Fin 29) c) 0
  obtain ⟨_,mark,_⟩:=texSelectedStartupFirstCountHeaderFieldsMaterial ha0 hN hw ha hA hr h0 hc hb hinner hp hB hbody hret
  have shortDeep : ∀ y live first last,B (S.put y live first last)=B y := fun y l f e=>
    (texSelectedStartupShortShelfDeepFields h0 hc hb hs hinner hp hB hbody hret y l f e).1
  have shortEnd : ∀ y live first last,E (S.put y live first last)=E y := by
    intro y live first last
    change texSelectedStartupHeaderDigitsMaterial hbody hret
      (texPreparedChildPutInnerShortShelf hb hs hinner hB hp hbody hret y live first last)=
        texSelectedStartupHeaderDigitsMaterial hbody hret y
    unfold texPreparedChildPutInnerShortShelf
    let raw:=texPreparedChildRawB hB hp hbody hret y
    let stripe:=consumedPackedKeepB hinner raw
    let shelf:=unaryShortShelfStamp hb (unitRulerOld hs stripe) live first last
    let next:=unitRulerPack hs shelf (unitRulerBits stripe)
    let nextRaw:=unitRulerPack (consumedInnerPositive _ hinner)
      (unitRulerPack hinner next (unitRulerBits (consumedPackedInner hinner raw))) (unitRulerBits raw)
    have fields:=texPreparedChildReplaceRawBBankFields hB hp hbody hret y nextRaw
    exact congrArg₂ (unitRulerPack (by decide : 0<4)) fields.2.2.2.2.1 fields.2.2.2.2.2.1
  have bRows : ∀ q x y,A (T q x y).writeA=A x ∧ B (T q x y).writeB=B y :=
    texActualLiteralT5ObserverRows S old A B oldDeep (fun y v=>(mark y v).1) shortDeep
  have eRows : ∀ q x y,A (T q x y).writeA=A x ∧ E (T q x y).writeB=E y :=
    texActualLiteralT5ObserverRows S old A E oldEnd (fun y v=>(mark y v).2) shortEnd
  have actual:=texActualObserverRowsEveryPrefixMaterial T A B bRows c t
  have ends:=texActualObserverRowsEveryPrefixMaterial T A E eRows c t
  exact ⟨bRows,eRows,actual.1,actual.2,ends.2⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal current selected row and prefix observer proof, now for the
complete original header flags and independent token digit. All actual
row cases and physical writes are the authentic native source. No
new execution or immutable scratch premise is introduced. -/
theorem texSelectedStartupFin146HeaderEveryPrefixMaterial {r a p b : Nat}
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
    (c : Configuration 146 (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b)) (t : Nat) :
    let base:=texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let T:=texFixedActualOriginalRefinedFin146 hw hc ha hb hA hr hp hB hbody hret base
    let A:=texSelectedStartupDeepA ha0 hN hw ha hA hr
    let B:=texSelectedStartupDeepB h0 hc hb hp hB hbody hret
    let E:=fun w : Fin (TexFixedArithFullB p b)=>texSelectedStartupHeaderDigitsMaterial hbody hret w
    (∀ q x y,A (T q x y).writeA=A x ∧ B (T q x y).writeB=B y) ∧
    (∀ q x y,A (T q x y).writeA=A x ∧ E (T q x y).writeB=E y) ∧
    (∀ z,A ((run T c t).tapeA z)=A (c.tapeA z)) ∧
    (∀ z,B ((run T c t).tapeB z)=B (c.tapeB z)) ∧
    (∀ z,E ((run T c t).tapeB z)=E (c.tapeB z)) := by
  intro base T A B E
  let aa:=UnitRulerB (ConsumedPackedB a)
  let bb:=TexFixedArithBase b
  let U:=texFixedActualSecondCountCodec hw hc ha hb hA hr hp hB hbody hret
  let second:=texFixedActualSecondRulerMachine hw hc ha hb hA hr hp hB hbody hret
  let P:=texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
  let shortLoA:=fun w=>rulerLowBit (unitRulerBits (P.readA w))
  let shortLoB:=fun w=>rulerLowBit (unitRulerBits (P.readB w))
  let lastB:=fun w : Fin (TexFixedArithFullB p b)=>(texChildHeaderPackedWriter hbody).last (unitRulerOld hret w)
  let dispatch:=texFixedActualOriginalSecondDispatcher hw hc ha hb hA hr hp hB hbody hret base
  let rawCopy:=unaryShortStageOnATable aa (UnitRulerB bb) hw (consumedInnerPositive bb hc)
  let copy:=texFixedSecondLiftBank P rawCopy
  let rewind:=unaryShortTwoRewindTable shortLoA shortLoB
  let exit:=unaryBHeaderExitTable (a:=TexSelectedAllocatorFullA r a) lastB
  let T140:=phaseSpliceWhenTable dispatch copy literalSecondCopyGate (0:Fin 2)
  let T144:=phaseSpliceTable T140 rewind (phaseSpliceNewMode 138 (1:Fin 2)) (0:Fin 4)
  obtain ⟨baseDeep,baseEnd,_,_,_⟩ :=
    texSelectedStartupFin116HeaderEveryPrefixMaterial ha0 hN hw ha hA hr h0 hc hb hs hinner hp hB hbody hret
      (phaseSpliceView (0:Fin 116) c) 0
  obtain ⟨seed,secondDeep,secondEnd⟩ :=
    texSelectedStartupSecondCountHeaderRowsMaterial ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret
  have dispatchDeep : ∀ q x y,A (dispatch q x y).writeA=A x ∧ B (dispatch q x y).writeB=B y :=
    texActualSecondDispatcherObserverRows base second U.singleB A B baseDeep secondDeep (fun y=>(seed y).1)
  have dispatchEnd : ∀ q x y,A (dispatch q x y).writeA=A x ∧ E (dispatch q x y).writeB=E y :=
    texActualSecondDispatcherObserverRows base second U.singleB A E baseEnd secondEnd (fun y=>(seed y).2)
  have copyRows : ∀ q x y,A (copy q x y).writeA=A x ∧
      B (copy q x y).writeB=B y ∧ E (copy q x y).writeB=E y := by
    intro q x y
    let row:=rawCopy q (P.readA x) (P.readB y)
    have rawFacts:=rulerSingleCopyProtectedRows (packedRulerDouble (UnitRulerB bb) aa (consumedInnerPositive bb hc) hw)
      q (P.readB y) (P.readA x)
    have rawA : unitRulerOld hw row.writeA=unitRulerOld hw (P.readA x) := rawFacts.2
    have rawB : row.writeB=P.readB y := rawFacts.1
    constructor
    · change A (if row.writeA=P.readA x then x else P.putA x row.writeA)=A x
      split
      · rfl
      · have h:=texFixedSecondAReplaceRead ha hA hr x row.writeA
        have preserve := (congrArg (unitRulerOld hw) h).trans rawA
        exact congrArg (fun v=>consumedPackedKeepB ha0 (unitRulerOld hN v)) preserve
    · change B (if row.writeB=P.readB y then y else P.putB y row.writeB)=B y ∧
        E (if row.writeB=P.readB y then y else P.putB y row.writeB)=E y
      rw [ite_eq_left rawB]
      exact ⟨rfl,rfl⟩
  have row140Deep:=phaseSpliceWhenObserverRows dispatch copy literalSecondCopyGate (0:Fin 2) A B
    dispatchDeep (fun q x y=>⟨(copyRows q x y).1,(copyRows q x y).2.1⟩)
  have row140End:=phaseSpliceWhenObserverRows dispatch copy literalSecondCopyGate (0:Fin 2) A E
    dispatchEnd (fun q x y=>⟨(copyRows q x y).1,(copyRows q x y).2.2⟩)
  have row144Deep:=phaseSpliceObserverRows T140 rewind (phaseSpliceNewMode 138 (1:Fin 2)) (0:Fin 4)
    A B row140Deep (unaryShortTwoRewindObserverRows shortLoA shortLoB A B)
  have row144End:=phaseSpliceObserverRows T140 rewind (phaseSpliceNewMode 138 (1:Fin 2)) (0:Fin 4)
    A E row140End (unaryShortTwoRewindObserverRows shortLoA shortLoB A E)
  have deepRows : ∀ q x y,A (T q x y).writeA=A x ∧ B (T q x y).writeB=B y :=
    phaseSpliceObserverRows T144 exit (phaseSpliceNewMode 140 (3:Fin 4)) (0:Fin 2)
      A B row144Deep (unaryBHeaderExitObserverRows lastB A B)
  have endRows : ∀ q x y,A (T q x y).writeA=A x ∧ E (T q x y).writeB=E y :=
    phaseSpliceObserverRows T144 exit (phaseSpliceNewMode 140 (3:Fin 4)) (0:Fin 2)
      A E row144End (unaryBHeaderExitObserverRows lastB A E)
  have actual:=texActualObserverRowsEveryPrefixMaterial T A B deepRows c t
  have ends:=texActualObserverRowsEveryPrefixMaterial T A E endRows c t
  exact ⟨deepRows,endRows,actual.1,actual.2,ends.2⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal current selected row and prefix observer proof, now for the
complete original header flags and independent token digit. All actual
row cases and physical writes are the authentic native source. No
new execution or immutable scratch premise is introduced. -/
theorem texSelectedStartupExpandedWidthHeaderEveryPrefixMaterial {r a p b : Nat}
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
    (k : Nat) (c : Configuration (146+(18+4*(k+1))+2+2+1+8) (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b)) (t : Nat) :
    let base:=texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let T:=texFixedActualOriginalExpandedWidthTableMaterial hN hc hw ha hb hA hr hp hs hinner hB hbody hret base k
    let A:=texSelectedStartupDeepA ha0 hN hw ha hA hr
    let B:=texSelectedStartupDeepB h0 hc hb hp hB hbody hret
    let E:=fun w : Fin (TexFixedArithFullB p b)=>texSelectedStartupHeaderDigitsMaterial hbody hret w
    (∀ q x y,A (T q x y).writeA=A x ∧ B (T q x y).writeB=B y) ∧
    (∀ q x y,A (T q x y).writeA=A x ∧ E (T q x y).writeB=E y) ∧
    (∀ z,A ((run T c t).tapeA z)=A (c.tapeA z)) ∧
    (∀ z,B ((run T c t).tapeB z)=B (c.tapeB z)) ∧
    (∀ z,E ((run T c t).tapeB z)=E (c.tapeB z)) := by
  intro base T A B E
  let aa:=UnitRulerB (ConsumedPackedB a)
  let bb:=TexFixedArithBase b
  let old:=texFixedActualOriginalRefinedFin146 hw hc ha hb hA hr hp hB hbody hret base
  let P:=texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
  let shortLoA:=fun w=>rulerLowBit (unitRulerBits (P.readA w))
  let place:=texFixedActualExpandedPlacementBankMaterial (b:=bb) (p:=p) ha hA hr k
  let placed:=texFixedActualExpandedPlacementTableMaterial ha hA hr k old
  let depRaw:=rulerSingleCopyTable (packedRulerDouble aa (UnitRulerB bb) hw (consumedInnerPositive bb hc))
  let dep:=texFixedSecondLiftBank P depRaw
  let stop:=phaseSpliceNewMode 146 (⟨18+4*(k+1)-1,by omega⟩ : Fin (18+4*(k+1)))
  let J:=phaseSpliceTable placed dep stop (0:Fin 2)
  let rewind:=signedRulerDriveTable (b:=TexFixedArithFullB p b) shortLoA .left .stay false
  let expanded:=texFixedActualOriginalExpandedAfter146MeasuredMaterial hw hc ha hb hA hr hp hB hbody hret old k
  let S:=texPreparedChildInnerShortCopyFields ha hA hr hb hs hinner hB hp hbody hret
  let width:=texFixedActualPreparedWidthRoundTripBankMaterial hN hw ha hA hr S
  obtain ⟨oldRows,oldEnd,_,_,_⟩ := texSelectedStartupFin146HeaderEveryPrefixMaterial ha0 hN hw ha hA hr h0 hc hb hs hinner hp hB hbody hret
    (phaseSpliceView (0:Fin 146) c) 0
  have placeRows {Y : Nat} (O : Fin (TexFixedArithFullB p b)→Fin Y) :
      ∀ q x y,A (place q x y).writeA=A x ∧ O (place q x y).writeB=O y :=
    texActualExpandedPlacementPrimitiveObserverRows k _ _ _ _ A O
  have depRows : ∀ q x y,A (dep q x y).writeA=A x ∧ B (dep q x y).writeB=B y ∧
      E (dep q x y).writeB=E y := by
    intro q x y
    let row:=depRaw q (P.readA x) (P.readB y)
    have raw:=rulerSingleCopyProtectedRows (packedRulerDouble aa (UnitRulerB bb) hw (consumedInnerPositive bb hc))
      q (P.readA x) (P.readB y)
    have rawA : row.writeA=P.readA x := raw.1
    have rawB : consumedPackedKeepB hc row.writeB=consumedPackedKeepB hc (P.readB y) :=
      (consumedPackedABFactors hw hc _ _ raw.2).1
    constructor
    · change A (if row.writeA=P.readA x then x else P.putA x row.writeA)=A x
      rw [ite_eq_left rawA]
    · change B (if row.writeB=P.readB y then y else P.putB y row.writeB)=B y ∧
        E (if row.writeB=P.readB y then y else P.putB y row.writeB)=E y
      split
      · exact ⟨rfl,rfl⟩
      · constructor
        · have h:=texFixedSecondBReplaceRead hb hp hB hbody hret y row.writeB
          have kept:=(congrArg (consumedPackedKeepB hc) h).trans rawB
          exact congrArg (fun v=>stationarySlotOld (by decide : 0<2) (consumedPackedKeepB h0 v)) kept
        · change E (texFixedSecondBReplace hb hp hB hbody hret y row.writeB)=E y
          have fields:=texRefinedActualSecondReplaceHoldsHeader hb hp hB hbody hret y row.writeB
          exact congrArg₂ (unitRulerPack (by decide : 0<4)) (congrArg (fun t=>t.2.1) fields) (congrArg Prod.fst fields)
  have expandedRows {Y : Nat} (O : Fin (TexFixedArithFullB p b)→Fin Y)
      (prior : ∀ q x y,A (old q x y).writeA=A x ∧ O (old q x y).writeB=O y)
      (deposited : ∀ q x y,A (dep q x y).writeA=A x ∧ O (dep q x y).writeB=O y) :
      ∀ q x y,A (expanded q x y).writeA=A x ∧ O (expanded q x y).writeB=O y := by
    have first:=phaseSpliceObserverRows old place (phaseSpliceNewMode 144 (1:Fin 2)) (⟨0,by omega⟩:Fin (18+4*(k+1))) A O prior (placeRows O)
    have after:=phaseSpliceObserverRows placed dep stop (0:Fin 2) A O first deposited
    exact phaseSpliceObserverRows J rewind (phaseSpliceNewMode (146+(18+4*(k+1))) (1:Fin 2)) (0:Fin 2) A O after
      (signedRulerDriveObserverRows shortLoA .left .stay false A O)
  have widthPut (w : Fin (TexSelectedAllocatorFullA r a)) (lo hi : Bool) :
      A (texFixedActualOriginalWidthStagePut hN hw ha hA hr w lo hi)=A w := by
    have h:=(texFixedActualOriginalWidthStageReadback hN hw ha hA hr w lo hi).1
    have keep:=(congrArg (unitRulerOld hN) h).trans
      (texOriginalWidthStagePutFields hN (texFixedActualOriginalWidthRead hw ha hA hr w) lo hi).1
    exact congrArg (consumedPackedKeepB ha0) keep
  have widthRows {Y : Nat} (O : Fin (TexFixedArithFullB p b)→Fin Y) :
      ∀ q x y,A (width q x y).writeA=A x ∧ O (width q x y).writeB=O y := by
    exact phaseSpliceObserverRows _ _ (3:Fin 4) (0:Fin 4) A O
      (texOriginalWidthStageObserverRows _ _ _ A O widthPut)
      (unaryShortTwoRewindObserverRows _ _ A O)
  have deepRows : ∀ q x y,A (T q x y).writeA=A x ∧ B (T q x y).writeB=B y :=
    texOriginalRepeatableWidthInterposeObserverRows expanded width ⟨114,by omega⟩
      (phaseSpliceOldMode 4 (0:Fin 4)) (phaseSpliceNewMode 4 (3:Fin 4)) A B
      (expandedRows B oldRows (fun q x y=>⟨(depRows q x y).1,(depRows q x y).2.1⟩))
      (widthRows B)
  have endRows : ∀ q x y,A (T q x y).writeA=A x ∧ E (T q x y).writeB=E y :=
    texOriginalRepeatableWidthInterposeObserverRows expanded width ⟨114,by omega⟩
      (phaseSpliceOldMode 4 (0:Fin 4)) (phaseSpliceNewMode 4 (3:Fin 4)) A E
      (expandedRows E oldEnd (fun q x y=>⟨(depRows q x y).1,(depRows q x y).2.2⟩))
      (widthRows E)
  have actual:=texActualObserverRowsEveryPrefixMaterial T A B deepRows c t
  have ends:=texActualObserverRowsEveryPrefixMaterial T A E endRows c t
  exact ⟨deepRows,endRows,actual.1,actual.2,ends.2⟩

end TwoTapes.Physical.Preparation
