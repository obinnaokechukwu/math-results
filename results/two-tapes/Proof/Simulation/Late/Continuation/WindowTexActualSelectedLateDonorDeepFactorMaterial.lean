module
public import WindowTexActualMovingStageObserversMaterial
public import WindowTexActualDonorProtectedMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The original deepest physical A observer is a projection of the
actual donor-protected tuple. It discards the independently writable
corrected exponent token, not an arbitrary new carrier. -/
theorem texActualSelectedLateDonorDeepFactorMaterial {p a:Nat}
    (h0:0<a) (hp:0<p) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (x y:Fin (TexActualSuccessShiftA p a))
    (held:texActualDonorProtectedMaterial hp hA x=texActualDonorProtectedMaterial hp hA y):
    consumedPackedKeepB h0 (texActualMovingStageNavReadMaterial hN hw ha hA hp x)=
      consumedPackedKeepB h0 (texActualMovingStageNavReadMaterial hN hw ha hA hp y) := by
  have raw:=congrArg (fun t:Fin 2×Fin 2×Fin 2×Fin p×Fin (TexActualDetectorDeepRawA a)=>t.2.2.2.2) held
  change texPreparedChildRawA hA hp (stationarySlotOld (by decide:0<2) x)=
    texPreparedChildRawA hA hp (stationarySlotOld (by decide:0<2) y) at raw
  unfold texActualMovingStageNavReadMaterial texSelectedAllocatorNavRead texFixedActualOriginalWidthRead texFixedSecondARead
  rw [raw]

end TwoTapes.Physical.Preparation
