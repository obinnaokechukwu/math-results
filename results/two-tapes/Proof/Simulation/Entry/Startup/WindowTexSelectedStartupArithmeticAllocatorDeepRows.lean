module
public import WindowTexSelectedStartupDeepCountFields
public import WindowTexActualSelectedConcreteArithmeticMeasuredMaterial
public import WindowTexActualSelectedFullStartupRawTable
public import WindowTexActualSelectedAllocatorProtectedFields
public import WindowTexOriginalActualAllocatorCyclicEveryPrefixWords

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Every actual arithmetic row echoes A and, when it authors B,
retains the separately selected original record and end marker. -/
theorem texSelectedStartupArithDeepRows {r a p b : Nat}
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
    let E:=fun w : Fin (TexFixedArithFullB p b)=>stationaryTaggedSlotLast (texHeaderBody hbody (unitRulerOld hret w))
    ∀ q x y,A (C q x y).writeA=A x ∧ B (C q x y).writeB=B y ∧ E (C q x y).writeB=E y := by
  intro C A B E
  have authored (w : Fin (TexFixedArithFullB p b)) (lo hi : Bool) :
      B (texActualSelectedArithAuthorWord h0 hc hb hp hB hbody hret w lo hi)=B w ∧
      E (texActualSelectedArithAuthorWord h0 hc hb hp hB hbody hret w lo hi)=E w := by
    have fields:=texActualSelectedArithAuthorCustody h0 hc hb hp hB hbody hret w lo hi
    exact ⟨congrArg (stationarySlotOld (by decide : 0<2)) fields.1,fields.2.2.2.1.2.1⟩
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
theorem texSelectedStartupAllocatorDeepRows {r a p b : Nat}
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
    let E:=fun w : Fin (TexFixedArithFullB p b)=>stationaryTaggedSlotLast (texHeaderBody hbody (unitRulerOld hret w))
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
  exact ⟨af.2.2.2.2,congrArg (stationarySlotOld (by decide : 0<2)) bf.2.2.2.2.2.2.1,bf.1⟩

end TwoTapes.Physical.Preparation
