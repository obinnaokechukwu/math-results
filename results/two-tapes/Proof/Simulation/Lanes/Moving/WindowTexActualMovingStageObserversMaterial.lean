module
public import WindowTexActualDetectorSelectedShortObserverFactors
public import WindowTexActualMovingSlotCapFactorMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual selected physical parent navigation field, underneath the
outer endpoint bit and inside the already verified fixed allocator.
Its equality follows from the complete original header body projection,
not from changing temporary incoming tuple or inventing a new guide. -/
def texActualMovingStageNavReadMaterial {p a : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (w : Fin (TexActualSuccessShiftA p a)) : Fin (ConsumedPackedB a) :=
  texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) w)

theorem texActualMovingStageObserversHeldMaterial {p a : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (x y : Fin (TexActualSuccessShiftA p a))
    (held : texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y) :
    texActualDetectorFixedShortRead hp ha hA x=texActualDetectorFixedShortRead hp ha hA y ∧
    texActualMovingStageNavReadMaterial hN hw ha hA hp x=texActualMovingStageNavReadMaterial hN hw ha hA hp y ∧
    texEpochSlotOneWindowCap x=texEpochSlotOneWindowCap y := by
  have header (z : Fin (TexActualSuccessShiftA p a)) :
      texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) z)=
        texHeaderBody hA (stationarySlotOld (by decide : 0<2)
          (texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp z).1) := by
    change texHeaderBody hA (texOriginalDirectDonorField hp (stationarySlotOld (by decide : 0<2) z))=_
    rw [texActualDetectorIncomingProtectedHeader hp z]
  refine ⟨texActualDetectorFixedShortReadFactors hp ha hA x y held,?_,texEpochIncomingWindowCapFactors hp x y held⟩
  unfold texActualMovingStageNavReadMaterial texSelectedAllocatorNavRead texFixedActualOriginalWidthRead texFixedSecondARead
  rw [header x,header y,held]

end TwoTapes.Physical.Preparation
