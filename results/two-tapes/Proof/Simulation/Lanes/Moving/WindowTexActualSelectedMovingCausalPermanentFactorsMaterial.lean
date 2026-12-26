module
public import WindowTexActualMovingStageObserversMaterial
public import WindowTexActualRootSelectedDeepAReplaceMaterial
public import WindowTexUnitSplitOriginalControl

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Both literal selected moving A observers preserve the same original
deepest A readout. The first observer retains the full donor-header
body; the second is already exactly the deepest-word projection. -/
theorem texActualSelectedMovingCausalPermanentFactorsMaterial {p a b:Nat}
    (ha0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a) (hp:0<p):
    let A:=TexActualSuccessShiftA p a
    let permanentA:=fun w:Option (TexTwoTapeOriginalWord A b)=>match w with
      | some (.inl x)=>some (texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp x)
      | _=>none
    let preObserver:=texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp
    let returnObserver:=fun w:Fin A=>consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    (∀ x y,preObserver x=preObserver y → permanentA (some (.inl x))=permanentA (some (.inl y))) ∧
    (∀ x y,returnObserver x=returnObserver y → permanentA (some (.inl x))=permanentA (some (.inl y))) :=by
  intro A permanentA preObserver returnObserver
  constructor
  · intro x y held
    have nav:texActualMovingStageNavReadMaterial hN hw ha hA hp x=
        texActualMovingStageNavReadMaterial hN hw ha hA hp y:=
      (texActualMovingStageObserversHeldMaterial hN hw ha hA hp x y held).2.1
    exact congrArg (fun w=>some (consumedPackedKeepB ha0 w)) nav
  · intro x y held
    exact congrArg some held

end TwoTapes.Physical.Preparation
