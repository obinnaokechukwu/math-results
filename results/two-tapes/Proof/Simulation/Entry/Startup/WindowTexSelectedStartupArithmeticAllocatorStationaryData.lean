module
public import WindowTexSelectedStartupFin116StationaryData
public import WindowTexSelectedStartupArithmeticAllocatorDeepRows

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Every actual classifier/arithmetic row holds the original
stationary lane tuple. This follows from the real author's separate
tagged data projection, not from the deep ruler equality. -/
theorem texSelectedStartupArithDataRows {r a p b : Nat}
    (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) :
    let C:=texActualSelectedConcreteArithmeticBank hw ha hA hr h0 hc hb hp hB hbody hret
    let D:=texSelectedStartupStationaryData (b:=b) hp hbody hret
    ∀ q x y,D (C q x y).writeB=D y := by
  intro C D
  have authored (w : Fin (TexFixedArithFullB p b)) (lo hi : Bool) :
      D (texActualSelectedArithAuthorWord h0 hc hb hp hB hbody hret w lo hi)=D w :=
    (texActualSelectedArithAuthorCustody h0 hc hb hp hB hbody hret w lo hi).2.2.2.1.1
  intro q x y
  dsimp only [C,texActualSelectedConcreteArithmeticBank,texActualSelectedPhysicalArithmeticTable]
  split
  · split
    · rfl
    · split
      · rfl
      · rfl
  · split
    · rfl
    · split
      · split
        · rfl
        · rfl
      · split
        · exact authored _ _ _
        · split
          · exact authored _ _ _
          · split
            · exact authored _ _ _
            · split
              · exact authored _ _ _
              · rfl

/-- Actual cyclic allocation writes independent counter and A guide,
while the actual retained B ancestor includes separately the data. -/
theorem texSelectedStartupAllocatorDataRows {r a p b : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (K : Nat) :
    let C:=texActualSelectedAllocatorCyclicBank ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret K
    let D:=texSelectedStartupStationaryData (b:=b) hp hbody hret
    ∀ q x y,D (C q x y).writeB=D y := by
  intro C D q x y
  let F:=texFixedAllocatorLensWithAncestors h0 hc hb hp hB hbody hret
  let putFirst:=texSelectedAllocatorNavPut ha0 hN hw ha hA hr true
  let putLater:=texSelectedAllocatorNavPut ha0 hN hw ha hA hr false
  let oldA:=texSelectedAllocatorProtectedA ha0 hN hw ha hA hr
  let lo:=fun w=>rulerLowBit (stationarySlotOld (by decide : 0<2) (stationarySlotPayload (by decide : 0<8) (F.oldWord w)))
  let hi:=fun w=>rulerHighBit (stationarySlotOld (by decide : 0<2) (stationarySlotPayload (by decide : 0<8) (F.oldWord w)))
  have row:=texOriginalActualAllocatorCyclicProtectsWords K F putFirst putLater lo hi oldA
    (texSelectedAllocatorProtectedAPut ha0 hN hw ha hA hr true)
    (texSelectedAllocatorProtectedAPut ha0 hN hw ha hA hr false) q x y
  have bHeld : F.oldWord (C q x y).writeB=F.oldWord y := row.2
  exact (texActualSelectedAllocatorProtectedBFields h0 hc hb hp hB hbody hret _ _ bHeld).2.1

end TwoTapes.Physical.Preparation
