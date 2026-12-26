module
public import WindowTexSelectedStartupExpandedWidthDeepFields
public import WindowTexSelectedStartupArithmeticAllocatorDeepRows
public import WindowTexActualSelectedFullStartupRawTable
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Every current fixed raw startup row, from physical q0 through
the true cyclic allocator, keeps the deepest original A/B and
recordEnd. This is stronger than only the first measured endpoint.
It neither freezes scratch nor introduces a run assumption. -/
theorem texSelectedFullStartupRawDeepEveryPrefix {r a p b : Nat}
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
    (k K : Nat)
    (c : Configuration (texActualSelectedFullStartupRawModeCount k K) (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b)) (t : Nat) :
    let base:=texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let T:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K
    let A:=texSelectedStartupDeepA ha0 hN hw ha hA hr
    let B:=texSelectedStartupDeepB h0 hc hb hp hB hbody hret
    let E:=fun w : Fin (TexFixedArithFullB p b)=>stationaryTaggedSlotLast (texHeaderBody hbody (unitRulerOld hret w))
    (∀ q x y,A (T q x y).writeA=A x ∧ B (T q x y).writeB=B y) ∧
    (∀ q x y,A (T q x y).writeA=A x ∧ E (T q x y).writeB=E y) ∧
    (∀ z,A ((run T c t).tapeA z)=A (c.tapeA z)) ∧
    (∀ z,B ((run T c t).tapeB z)=B (c.tapeB z)) ∧
    (∀ z,E ((run T c t).tapeB z)=E (c.tapeB z)) := by
  intro base T A B E
  let W:=texFixedActualOriginalExpandedWidthTableMaterial hN hc hw ha hb hA hr hp hs hinner hB hbody hret base k
  let arith:=texActualSelectedConcreteArithmeticBank hw ha hA hr h0 hc hb hp hB hbody hret
  let P:=texActualSelectedExpandedArithmeticTable hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k
  let N:=146+(18+4*(k+1))+2+2+1+8
  let alloc:=texActualSelectedAllocatorCyclicBank ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret K
  obtain ⟨widthDeep,widthEnd,_,_,_⟩ := texSelectedStartupExpandedWidthDeepEveryPrefix ha0 hN hw ha hA hr h0 hc hb hs hinner hp hB hbody hret k
    (phaseSpliceView (0:Fin N) c) 0
  have arithRows:=texSelectedStartupArithDeepRows ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret
  have allocRows:=texSelectedStartupAllocatorDeepRows ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret K
  have arithDeep : ∀ q x y,A (P q x y).writeA=A x ∧ B (P q x y).writeB=B y :=
    phaseSpliceObserverRows W arith ⟨146+(18+4*(k+1))+2+1,by omega⟩ (0:Fin 8) A B widthDeep
      (fun q x y=>⟨(arithRows q x y).1,(arithRows q x y).2.1⟩)
  have arithEnd : ∀ q x y,A (P q x y).writeA=A x ∧ E (P q x y).writeB=E y :=
    phaseSpliceObserverRows W arith ⟨146+(18+4*(k+1))+2+1,by omega⟩ (0:Fin 8) A E widthEnd
      (fun q x y=>⟨(arithRows q x y).1,(arithRows q x y).2.2⟩)
  have deep : ∀ q x y,A (T q x y).writeA=A x ∧ B (T q x y).writeB=B y :=
    phaseSpliceObserverRows P alloc (phaseSpliceNewMode N (7:Fin 8)) (texFrameSlotsCounterMode K (0:Fin 2) (0:Fin 6))
      A B arithDeep (fun q x y=>⟨(allocRows q x y).1,(allocRows q x y).2.1⟩)
  have ends : ∀ q x y,A (T q x y).writeA=A x ∧ E (T q x y).writeB=E y :=
    phaseSpliceObserverRows P alloc (phaseSpliceNewMode N (7:Fin 8)) (texFrameSlotsCounterMode K (0:Fin 2) (0:Fin 6))
      A E arithEnd (fun q x y=>⟨(allocRows q x y).1,(allocRows q x y).2.2⟩)
  have x:=texActualObserverRowsEveryPrefixMaterial T A B deep c t
  have y:=texActualObserverRowsEveryPrefixMaterial T A E ends c t
  exact ⟨deep,ends,x.1,x.2,y.2⟩

end TwoTapes.Physical.Preparation
