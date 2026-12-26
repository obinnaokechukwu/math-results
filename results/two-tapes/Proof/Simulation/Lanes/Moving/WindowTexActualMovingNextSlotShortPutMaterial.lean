module
public import WindowTexActualMovingStageObserversMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual physical second-short pair write through the original
second-count packed codec. It keeps the complete nav word including
the true origin and all permanent A data. -/
def texActualMovingNextSlotShortPutMaterial {p a : Nat}
    (hw : 0<UnitRulerB (ConsumedPackedB a)) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hp : 0<p)
    (w : Fin (TexActualSuccessShiftA p a)) (lo hi : Bool) : Fin (TexActualSuccessShiftA p a) :=
  let raw := stationarySlotOld (by decide : 0<2) w
  let lower := texFixedActualOriginalWidthRead hw ha hA hp raw
  stationarySlotWord (stationarySlotPayload (by decide : 0<2) w)
    (texFixedSecondAReplace ha hA hp raw (unitRulerPack hw lower (rulerTwoBits lo hi)))

theorem texActualMovingNextSlotShortPutFieldsMaterial {p a : Nat} (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a)) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hp : 0<p)
    (w : Fin (TexActualSuccessShiftA p a)) (lo hi : Bool) :
    let z := texActualMovingNextSlotShortPutMaterial hw ha hA hp w lo hi
    texActualMovingStageNavReadMaterial hN hw ha hA hp z=texActualMovingStageNavReadMaterial hN hw ha hA hp w ∧
    texActualDetectorFixedShortRead hp ha hA z=rulerTwoBits lo hi ∧
    stationarySlotPayload (by decide : 0<2) z=stationarySlotPayload (by decide : 0<2) w := by
  intro z
  let raw := stationarySlotOld (by decide : 0<2) w
  let lower := texFixedActualOriginalWidthRead hw ha hA hp raw
  let packed := unitRulerPack hw lower (rulerTwoBits lo hi)
  let new := texFixedSecondAReplace ha hA hp raw packed
  have top : stationarySlotOld (by decide : 0<2) z=new := stationarySlotOld_word (by decide : 0<2) _ _
  have second : texFixedSecondARead ha hA hp new=packed := texFixedSecondAReplaceRead ha hA hp raw packed
  have actualWidth : texFixedActualOriginalWidthRead hw ha hA hp new=lower := by
    unfold texFixedActualOriginalWidthRead
    rw [second]
    exact (unitRulerPackFields hw lower (rulerTwoBits lo hi)).1
  refine ⟨?_,?_,stationarySlotPayload_word (by decide : 0<2) _ _⟩
  · unfold texActualMovingStageNavReadMaterial texSelectedAllocatorNavRead
    rw [top]
    change unitRulerOld hN (texFixedActualOriginalWidthRead hw ha hA hp new)=unitRulerOld hN lower
    rw [actualWidth]
  · unfold texActualDetectorFixedShortRead
    rw [top,second]
    exact (unitRulerPackFields hw lower (rulerTwoBits lo hi)).2

end TwoTapes.Physical.Preparation
