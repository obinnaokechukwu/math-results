module
public import WindowTexActualMovingRetagObserverReplayMaterial
public import WindowTexActualMovingDetectorFitARowCustodyMaterial
public import WindowTexActualMovingDetectorFitBRowCustodyMaterial
public import WindowTexActualR6MovingFitShiftSeamMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Consequence of the true same original detector paid replay:
every physical prefix preserves full protected A and raw B old
word, and none is a parent return. Retag only changes control. -/
theorem texActualMovingFitReplayPrefixBCustodyMaterial {q Q p a b k r g:Nat}
    (hk:0<k)(hp:0<p)(hd:0<2*(p*(UnitRulerB b)))(hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))(hg:0<r)
    (D:(Fin (k+1) → Bool)≃Fin r)(E:Fin p≃TexOriginalLogicalRecord k g)
    (low high:Fin (TexActualSuccessShiftA p a) → Bool)
    (W:TexActualR6CoreWidthsMaterial)
    (fitWidth:texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (shiftWidth:texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (postWidth:W.movingWrite=112+(k+116)*(k-1+1))
    (lift:Fin (q+texActualR6CoreExtraMaterial W) → Fin Q)
    (S:Table Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexActualDetectorRawB p b))
    (x:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexActualDetectorRawB p b))(paid:Nat):
    let F:=texActualDetectorAllFitTable hk hp hd hh hr hg D E low high
    let base:=phaseSpliceView (0:Fin 90) x
    let seed:=texActualFixedLanePrefixSeedMaterial base (k-1)
    let output:=fun i=>lift (texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth i)
    (∀ t≤paid,run S x t=texActualMovingRetagCfgMaterial output (run F seed t)) →
    ∀ t≤paid,∀ z,stationarySlotOld (texEpochRecordGuidePos hg) ((run S x t).tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB z) := by
  intro F base seed output replay
  have rows:TexActualBRowObserverMaterial F (stationarySlotOld (texEpochRecordGuidePos hg)):=
    @texActualMovingDetectorAllFitBRowCustodyMaterial p a b k g r hk hp hd hh hr hg D E low high
  have seedB:seed.tapeB=x.tapeB:=(texActualMovingLaneSeedFieldsMaterial base (k-1)).2.2.1
  exact texActualMovingRetagBObserverReplayMaterial F S (stationarySlotOld (texEpochRecordGuidePos hg)) rows seed x output paid seedB replay

end TwoTapes.Physical.Preparation
