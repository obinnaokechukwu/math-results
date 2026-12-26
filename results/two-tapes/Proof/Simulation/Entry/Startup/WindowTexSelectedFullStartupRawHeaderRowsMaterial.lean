module
public import WindowTexSelectedStartupArithmeticAllocatorDeepRows
public import WindowTexSelectedStartupHeaderCountFieldsMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexSelectedFullStartupRawDeepFields
public import WindowTexSelectedStartupExpandedWidthHeaderRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal current selected row and prefix observer proof, now for the
complete original header flags and independent token digit. All actual
row cases and physical writes are the authentic native source. No
new execution or immutable scratch premise is introduced. -/
theorem texSelectedStartupArithHeaderRowsMaterial {r a p b : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) :
    let C:=texActualSelectedConcreteArithmeticBank hw ha hA hr h0 hc hb hp hB hbody hret
    let A:=texSelectedStartupDeepA ha0 hN hw ha hA hr
    let B:=texSelectedStartupDeepB h0 hc hb hp hB hbody hret
    let E:=fun w : Fin (TexFixedArithFullB p b)=>texSelectedStartupHeaderDigitsMaterial hbody hret w
    ∀ q x y,A (C q x y).writeA=A x ∧ B (C q x y).writeB=B y ∧ E (C q x y).writeB=E y := by
  intro C A B E
  have authored (w : Fin (TexFixedArithFullB p b)) (lo hi : Bool) :
      B (texActualSelectedArithAuthorWord h0 hc hb hp hB hbody hret w lo hi)=B w ∧
      E (texActualSelectedArithAuthorWord h0 hc hb hp hB hbody hret w lo hi)=E w := by
    have fields:=texActualSelectedArithAuthorCustody h0 hc hb hp hB hbody hret w lo hi
    have header:=fields.2.2.2.1
    exact ⟨congrArg (stationarySlotOld (by decide : 0<2)) fields.1,congrArg₂ (unitRulerPack (by decide : 0<4)) header.2.2.2.1 header.2.2.2.2.1⟩
  intro q x y
  dsimp only [C,texActualSelectedConcreteArithmeticBank,texActualSelectedPhysicalArithmeticTable]
  split
  · split
    · exact ⟨rfl,rfl,rfl⟩
    · split
      · exact ⟨rfl,rfl,rfl⟩
      · exact ⟨rfl,rfl,rfl⟩
  · split
    · exact ⟨rfl,rfl,rfl⟩
    · split
      · split
        · exact ⟨rfl,rfl,rfl⟩
        · exact ⟨rfl,rfl,rfl⟩
      · split
        · exact ⟨rfl,authored _ _ _⟩
        · split
          · exact ⟨rfl,authored _ _ _⟩
          · split
            · exact ⟨rfl,authored _ _ _⟩
            · split
              · exact ⟨rfl,authored _ _ _⟩
              · exact ⟨rfl,rfl,rfl⟩

/-- Actual cyclic allocator rows preserve the deepest A and B record
and separately the actual tagged Fin2 end. The navigation and
counter are really written; no mutable scratch equality is asserted. -/
theorem texSelectedStartupAllocatorHeaderRowsMaterial {r a p b : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (K : Nat) :
    let C:=texActualSelectedAllocatorCyclicBank ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret K
    let A:=texSelectedStartupDeepA ha0 hN hw ha hA hr
    let B:=texSelectedStartupDeepB h0 hc hb hp hB hbody hret
    let E:=fun w : Fin (TexFixedArithFullB p b)=>texSelectedStartupHeaderDigitsMaterial hbody hret w
    ∀ q x y,A (C q x y).writeA=A x ∧ B (C q x y).writeB=B y ∧ E (C q x y).writeB=E y := by
  intro C A B E q x y
  let F:=texFixedAllocatorLensWithAncestors h0 hc hb hp hB hbody hret
  let putFirst:=texSelectedAllocatorNavPut ha0 hN hw ha hA hr true
  let putLater:=texSelectedAllocatorNavPut ha0 hN hw ha hA hr false
  let oldA:=texSelectedAllocatorProtectedA ha0 hN hw ha hA hr
  let lo:=fun w=>rulerLowBit (stationarySlotOld (by decide : 0<2) (stationarySlotPayload (by decide : 0<8) (F.oldWord w)))
  let hi:=fun w=>rulerHighBit (stationarySlotOld (by decide : 0<2) (stationarySlotPayload (by decide : 0<8) (F.oldWord w)))
  have row:=texOriginalActualAllocatorCyclicProtectsWords K F putFirst putLater lo hi oldA
    (texSelectedAllocatorProtectedAPut ha0 hN hw ha hA hr true)
    (texSelectedAllocatorProtectedAPut ha0 hN hw ha hA hr false) q x y
  have aHeld : oldA (C q x y).writeA=oldA x := row.1
  have bHeld : F.oldWord (C q x y).writeB=F.oldWord y := row.2
  have af:=texActualSelectedAllocatorProtectedAFields ha0 hN hw ha hA hr _ _ aHeld
  have bf:=texActualSelectedAllocatorProtectedBFields h0 hc hb hp hB hbody hret _ _ bHeld
  exact ⟨af.2.2.2.2,congrArg (stationarySlotOld (by decide : 0<2)) bf.2.2.2.2.2.2.1,congrArg₂ (unitRulerPack (by decide : 0<4)) bf.2.2.2.1 bf.2.2.2.2.1⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal current selected row and prefix observer proof, now for the
complete original header flags and independent token digit. All actual
row cases and physical writes are the authentic native source. No
new execution or immutable scratch premise is introduced. -/
theorem texSelectedFullStartupRawHeaderEveryPrefixMaterial {r a p b : Nat}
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
    let E:=fun w : Fin (TexFixedArithFullB p b)=>texSelectedStartupHeaderDigitsMaterial hbody hret w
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
  obtain ⟨widthDeep,widthEnd,_,_,_⟩ := texSelectedStartupExpandedWidthHeaderEveryPrefixMaterial ha0 hN hw ha hA hr h0 hc hb hs hinner hp hB hbody hret k
    (phaseSpliceView (0:Fin N) c) 0
  have arithRows:=texSelectedStartupArithHeaderRowsMaterial ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret
  have allocRows:=texSelectedStartupAllocatorHeaderRowsMaterial ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret K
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
