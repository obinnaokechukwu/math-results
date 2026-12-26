module
public import WindowTexActualEpochIncomingTemplateFields
public import WindowTexActualMovingStageObserversMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Current selected physical navigation high uses the literal
protected raw donor header. The scratch body's equality alone
suffices for the actual whole-slot high reader, with no assumption
about either temporary endpoint digit or the selected lane data. -/
theorem texActualSelectedIncomingWholeHighFactorsMaterial {p a : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (x y : Fin (TexActualSuccessShiftA p a))
    (held : texEpochIncomingTemplateBody (h:=TexActualDetectorDeepRawA a) hp x=
      texEpochIncomingTemplateBody hp y) :
    rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp x))=
      rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp y)) := by
  have header (z : Fin (TexActualSuccessShiftA p a)) :
      texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) z)=
        texHeaderBody hA (stationarySlotOld (by decide : 0<2)
          (texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp z).1) := by
    change texHeaderBody hA (texOriginalDirectDonorField hp (stationarySlotOld (by decide : 0<2) z))=_
    rw [texActualDetectorIncomingProtectedHeader hp z]
  have raw : (texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp x).1=
    (texEpochIncomingSlotProtected hp y).1 := held
  unfold texActualMovingStageNavReadMaterial texSelectedAllocatorNavRead texFixedActualOriginalWidthRead texFixedSecondARead
  rw [header x,header y,raw]

/-- The actual temporary outer sentinel written by the paid
broadcast is exactly the original incoming sentinel read. -/
theorem texActualSelectedIncomingStopPhysicalMaterial {p a : Nat} (hp : 0<p)
    (w : Fin (TexActualSuccessShiftA p a)) :
    texEpochIncomingTemplateStop (h:=TexActualDetectorDeepRawA a) hp w=
      decide (stationarySlotPayload (by decide : 0<2) w=(1:Fin 2)) := by
  unfold texEpochIncomingTemplateStop
  rw [texOriginalDirectActualAFieldOrderEndpoint]

end TwoTapes.Physical.Preparation
