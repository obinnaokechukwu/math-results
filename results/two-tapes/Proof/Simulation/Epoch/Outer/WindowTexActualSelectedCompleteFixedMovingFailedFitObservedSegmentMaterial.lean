module
public import WindowTexActualMovingFitReplayPrefixCustodyMaterial
public import WindowTexActualObservedPaidSegmentMaterial
public import WindowTexActualMovingStageObserversMaterial
public import WindowTexActualHeaderDigitObserverFactorsMaterial
public import WindowTexActualMovingFitReplayPrefixACustodyMaterial
public import WindowTexActualMovingFitReplayPrefixBCustodyMaterial
public import WindowTexActualMovingFitReplayProperMaterial
public import WindowTexActualMovingDetectorFitBRowCustodyMaterial
public import WindowTexActualR6MovingFitShiftSeamMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Actual measured detector replay packaged into a compact observed segment.
The native actual detector output supplies replay, Work and visits, all of
the identical physical run at the literal attained paid clock. -/
theorem texActualSelectedCompleteFixedMovingFailedFitObservedSegmentMaterial
    {q Q p a b k r g v:Nat}{Control Cmd Sym Reply:Type}
    (hk:0<k)(hp:0<p)(hd:0<2*(p*(UnitRulerB b)))(hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))(hg:0<r)
    (hN:0<ConsumedPackedB a)(hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))(hA:0<TexActualDetectorDeepRawA a)
    (D:(Fin (k+1) → Bool)≃Fin r)(E:Fin p≃TexOriginalLogicalRecord k g)
    (low high:Fin (TexActualSuccessShiftA p a) → Bool)
    (W:TexActualR6CoreWidthsMaterial)
    (fitWidth:texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (shiftWidth:texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (postWidth:W.movingWrite=112+(k+116)*(k-1+1))
    (lift:Fin (q+texActualR6CoreExtraMaterial W) → Fin Q)(inj:Function.Injective lift)
    (S:Table Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexActualDetectorRawB p b))
    (M:TrailingMachine v Control Cmd Sym Reply)(source:CommandSchedule Cmd)(coins:CoinTable)
    (wrap:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexActualDetectorRawB p b)→TrailingState v Control Sym Cmd)
    (ownsA ownsB:Int→Prop)
    (x:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexActualDetectorRawB p b))(paid:Nat)
    (report:Nat→List (TrailingReport v Cmd Reply)):
    let F:=texActualDetectorAllFitTable hk hp hd hh hr hg D E low high
    let base:=phaseSpliceView (0:Fin 90) x
    let seed:=texActualFixedLanePrefixSeedMaterial base (k-1)
    let output:=fun i=>lift (texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth i)
    (∀ t≤paid,run S x t=texActualMovingRetagCfgMaterial output (run F seed t)) →
    (∀ t≤paid,texUnitOriginalRunWork M source coins t (wrap x)=some (wrap (run S x t),report t)) →
    (∀ t≤paid,ownsA (run S x t).headA∧ownsB (run S x t).headB) →
    TexActualObservedPaidSegmentMaterial S M source coins wrap
      (texActualMovingStageNavReadMaterial hN hw ha hA hp)
      (texActualHeaderDigitObserveMaterial hd hr (texEpochRecordGuidePos hg))
      (lift (texActualR6ReturnedModeMaterial q W)) ownsA ownsB x paid (report paid) := by
  intro F base seed output replay work visits
  have fields:=texActualMovingFitReplayPrefixCustodyMaterial hk hp hd hh hr hg D E low high W fitWidth shiftWidth postWidth lift inj S x paid replay
  refine ⟨work paid le_rfl,(fun t ht=>⟨report t,work t ht⟩),visits,(fun t ht=>(fields t ht.le).1),?_,?_⟩
  · intro t ht z
    exact (texActualMovingStageObserversHeldMaterial hN hw ha hA hp ((run S x t).tapeA z) (x.tapeA z) ((fields t ht).2.1 z)).2.1
  · intro t ht z
    exact texActualHeaderDigitRawFactorMaterial hd hr (texEpochRecordGuidePos hg) ((run S x t).tapeB z) (x.tapeB z) ((fields t ht).2.2 z)

end TwoTapes.Physical.Preparation
