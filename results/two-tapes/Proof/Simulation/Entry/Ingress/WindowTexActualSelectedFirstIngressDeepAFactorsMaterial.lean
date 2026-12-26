module
public import WindowTexActualFirstReturnSelectedStageAViewMaterial
public import WindowTexActualDonorProtectedMaterial
public import WindowTexActualRootSelectedDeepAReplaceMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The two original physical staging/donor field owners each
preserve the actual selected permanent deepest A readout. -/
theorem texActualSelectedFirstIngressDeepAFactorsMaterial {p a:Nat}
    (ha0:0<a) (hp:0<p) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA:0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) :
    let deep:Fin (2*TexSelectedAllocatorFullA p a) → Fin a:=
      texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp
    (∀ x y,stationaryTaggedSlotOld hp (texOriginalDirectOldAFieldOrder hp (stationarySlotOld (by decide:0<2) x))=
      stationaryTaggedSlotOld hp (texOriginalDirectOldAFieldOrder hp (stationarySlotOld (by decide:0<2) y)) → deep x=deep y) ∧
    (∀ x y,texActualDonorProtectedMaterial hp hA x=texActualDonorProtectedMaterial hp hA y → deep x=deep y) :=by
  intro deep
  constructor
  · intro x y held
    exact (texActualFirstReturnSelectedStageOldFieldsMaterial hp ha0 hN hw ha hA x y held).2
  · intro x y held
    have eq:=congrArg (fun t:Fin 2×Fin 2×Fin 2×Fin p×Fin (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))=>
      consumedPackedKeepB ha0 (unitRulerOld hN (unitRulerOld hw (unitRulerOld ha t.2.2.2.2)))) held
    exact eq
end TwoTapes.Physical.Preparation
