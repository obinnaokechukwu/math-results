module
public import WindowTexSelectedStartupFin116DeepFields
public import WindowTexSelectedStartupSecondCountDeepRows
public import WindowPhysicalSelectedSpliceObserverRows
public import WindowTexFixedActualOriginalRefinedFin146Material

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact selected Fin146 original initialization, including the real
second count, short-ruler copy, two rewinds and header exit, preserves
all three specified permanent physical observers at every actual row
and prefix, with no claim that mutable guide/scratch fields stay fixed. -/
theorem texSelectedStartupFin146DeepEveryPrefix {r a p b : Nat}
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
    let E:=fun w : Fin (TexFixedArithFullB p b)=>stationaryTaggedSlotLast (texHeaderBody hbody (unitRulerOld hret w))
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
    texSelectedStartupFin116DeepEveryPrefix ha0 hN hw ha hA hr h0 hc hb hs hinner hp hB hbody hret
      (phaseSpliceView (0:Fin 116) c) 0
  obtain ⟨seed,secondDeep,secondEnd⟩ :=
    texSelectedStartupSecondCountDeepRows ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret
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
