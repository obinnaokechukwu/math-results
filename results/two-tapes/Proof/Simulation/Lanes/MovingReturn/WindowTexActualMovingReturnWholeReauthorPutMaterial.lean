module
public import WindowTexActualMovingNextSlotShortPutMaterial
public import WindowTexActualMovingStageObserversMaterial
public import WindowTexActualSelectedAllocatorNavA

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Reconstruct a current parent slot's real navigation pair/origin
from its original physical painter; clear obsolete child short bits.
The caller uses the fixed first painter only at its own first slot,
and the fixed later painter on every other active slot. -/
def texActualMovingReturnWholeReauthorPutMaterial {p a : Nat} (h0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a)) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hp : 0<p)
    (first : Bool) (w : Fin (TexActualSuccessShiftA p a)) (lo hi : Bool) : Fin (TexActualSuccessShiftA p a) :=
  let raw := stationarySlotOld (by decide : 0<2) w
  let z := stationarySlotWord (stationarySlotPayload (by decide : 0<2) w)
    (texSelectedAllocatorNavPut h0 hN hw ha hA hp first raw lo hi)
  texActualMovingNextSlotShortPutMaterial hw ha hA hp z false false

theorem texActualMovingReturnWholeReauthorPutFieldsMaterial {p a : Nat} (h0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a)) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hp : 0<p)
    (first : Bool) (w : Fin (TexActualSuccessShiftA p a)) (lo hi : Bool) :
    let nav := texActualMovingStageNavReadMaterial hN hw ha hA hp
    let z := texActualMovingReturnWholeReauthorPutMaterial h0 hN hw ha hA hp first w lo hi
    consumedPackedKeepB h0 (nav z)=consumedPackedKeepB h0 (nav w) ∧
    unitRulerBits (nav z)=rulerTwoBits lo hi ∧
    texSelectedAllocatorRawOrigin h0 (nav z)=(first && lo) ∧
    texActualDetectorFixedShortRead hp ha hA z=rulerTwoBits false false ∧
    stationarySlotPayload (by decide : 0<2) z=stationarySlotPayload (by decide : 0<2) w := by
  intro nav z
  let raw := stationarySlotOld (by decide : 0<2) w
  let r := texSelectedAllocatorNavPut h0 hN hw ha hA hp first raw lo hi
  let mid := stationarySlotWord (stationarySlotPayload (by decide : 0<2) w) r
  obtain ⟨navHold,clear,edge⟩ := texActualMovingNextSlotShortPutFieldsMaterial hN hw ha hA hp mid false false
  have midOld : stationarySlotOld (by decide : 0<2) mid=r := stationarySlotOld_word (by decide : 0<2) _ _
  have exactNav : nav z=texSelectedAllocatorNavRead hN hw ha hA hp r := by
    change texActualMovingStageNavReadMaterial hN hw ha hA hp (texActualMovingNextSlotShortPutMaterial hw ha hA hp mid false false)=_
    rw [navHold]
    unfold texActualMovingStageNavReadMaterial
    rw [midOld]
  obtain ⟨rawHold,bits,home,_,_,_,_⟩ := texSelectedAllocatorNavPutFields h0 hN hw ha hA hp first raw lo hi
  refine ⟨?_,?_,?_,clear,?_⟩
  · rw [exactNav]; exact rawHold
  · rw [exactNav]; exact bits
  · rw [exactNav]; exact home
  · exact edge.trans (stationarySlotPayload_word (by decide : 0<2) _ _)

end TwoTapes.Physical.Preparation
