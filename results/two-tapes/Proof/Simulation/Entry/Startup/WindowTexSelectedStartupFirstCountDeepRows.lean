module
public import WindowTexSelectedStartupDeepCountFields
public import WindowUnaryActualRulerDoubleProtectedRows
public import WindowTexFixedActualSecondRulerStaticObserversMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual protected first-count row lift has literal raw
readbacks and retains the stationary tagged recordEnd plane. -/
theorem texSelectedPreparedLiftRawRowReadback {a b r p : Nat}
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
    stationaryTaggedSlotLast (texHeaderBody hbody (unitRulerOld hret row.writeB))=
      stationaryTaggedSlotLast (texHeaderBody hbody (unitRulerOld hret y)) := by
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
      exact ⟨fields.1,fields.2.2.1⟩

/-- Actual chosen AB and BA first-count banks keep the two deepest
permanent words, and the independently nested recordEnd. The two raw
ruler banks are literally those selected in the real startup table. -/
theorem texSelectedStartupFirstCountBankDeepRows {r a p b : Nat}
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
    let E:=fun w : Fin (TexFixedArithFullB p b)=>stationaryTaggedSlotLast (texHeaderBody hbody (unitRulerOld hret w))
    ∀ (onA : Bool) q x y,
      let T:=if onA then ab else ba
      let row:=texPreparedLiftSixBank hA hr hB hp hbody hret T q x y
      A row.writeA=A x ∧ B row.writeB=B y ∧ E row.writeB=E y := by
  intro aa bb ab ba A B E onA q x y T row
  let a':=texPreparedChildRawA hA hr x
  let b':=texPreparedChildRawB hB hp hbody hret y
  let raw:=T q a' b'
  obtain ⟨readA,readB,recordEnd⟩ := texSelectedPreparedLiftRawRowReadback hA hr hB hp hbody hret T q x y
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

/-- The exact literal first-count controller on the chosen physical
alphabet preserves deepest A/B and independent recordEnd at every
actual prefix. Reuses the native unaryCount observer-row proof. -/
theorem texSelectedStartupFirstCountDeepEveryPrefix {r a p b : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (c : Configuration 21 (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b)) (t : Nat) :
    let aa:=ConsumedPackedA (UnitRulerB (ConsumedPackedB a))
    let bb:=UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    let raw:=packedUnaryCount aa bb ha hinner (fun _=>false) (fun _=>false) (fun _=>false)
    let U:=texPreparedBankCountCodec hA hr hB hp hbody hret raw
    let ab:=texPreparedLiftSixBank hA hr hB hp hbody hret (rulerDoubleTable (consumedPackedAB aa bb ha hinner))
    let ba:=texPreparedLiftSixBank hA hr hB hp hbody hret (rulerSwapTable (rulerDoubleTable (consumedPackedBA aa bb ha hinner)))
    let R:=run (unaryCountTable U ab ba) c
    let A:=texSelectedStartupDeepA ha0 hN hw ha hA hr
    let B:=texSelectedStartupDeepB h0 hc hb hp hB hbody hret
    let E:=fun w : Fin (TexFixedArithFullB p b)=>stationaryTaggedSlotLast (texHeaderBody hbody (unitRulerOld hret w))
    (∀ z,A ((R t).tapeA z)=A (c.tapeA z)) ∧
    (∀ z,B ((R t).tapeB z)=B (c.tapeB z)) ∧
    (∀ z,E ((R t).tapeB z)=E (c.tapeB z)) := by
  intro aa bb raw U ab ba R A B E
  obtain ⟨seedA,markB,seedB⟩:=texSelectedStartupFirstCountDeepFields ha0 hN hw ha hA hr h0 hc hb hinner hp hB hbody hret
  have pairRows:=texSelectedStartupFirstCountBankDeepRows ha0 hN hw ha hA hr h0 hc hb hinner hp hB hbody hret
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
  have abSame:=texActualObserverRowsEveryPrefixMaterial (unaryCountTable U ab ba) A B aRows c t
  have eSame:=texActualObserverRowsEveryPrefixMaterial (unaryCountTable U ab ba) A E eRows c t
  exact ⟨abSame.1,abSame.2,eSame.2⟩

end TwoTapes.Physical.Preparation
