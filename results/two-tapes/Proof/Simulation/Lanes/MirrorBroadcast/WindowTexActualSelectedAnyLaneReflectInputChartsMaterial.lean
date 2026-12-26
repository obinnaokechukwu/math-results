module
public import WindowTexActualSelectedAnyLaneReachMirrorMaterial
public import WindowTexActualFirstReflectAChartsMaterial
public import WindowTexActualSelectedFirstReflect36Material
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact protected input short, origin and high at the attained
mirror config, separately proved to avoid elaborating the full
physical Reflect36 execution together with input chart transport. -/
theorem texActualSelectedAnyLaneReflectInputChartsMaterial {p a b r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p)
    (order : Configuration 13 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (rc : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (before : Int→Fin (TexActualSuccessShiftA p a))
    (A1 Bc : Int) (K m : Nat)
    (rcPose : rc=⟨0,order.tapeA,order.tapeB,A1,Bc-2⟩)
    (short : ∀ i<m,rulerLowBit (texActualDetectorFixedShortRead hp ha hA (before (A1+Int.ofNat i)))=decide (i=0))
    (origin : ∀ i≤6*m,texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (before (A1+Int.ofNat i))=decide (i=0))
    (whole : ∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (before (A1+Int.ofNat i))))=decide (i+1=K*m))
    (orderProtected : ∀ z,texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (order.tapeA z)=
      texEpochIncomingSlotProtected hp (before z))
    :
    (∀ i<m,rulerLowBit (texActualDetectorFixedShortRead hp ha hA (rc.tapeA (rc.headA+Int.ofNat i)))=decide (i=0)) ∧
    (∀ i≤6*m,texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (rc.tapeA (rc.headA+Int.ofNat i))=decide (i=0)) ∧
    (∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (rc.tapeA (rc.headA+Int.ofNat i))))=decide (i+1=K*m)) := by
  have rA : rc.tapeA=order.tapeA := congrArg Configuration.tapeA rcPose
  have rHead : rc.headA=A1 := congrArg Configuration.headA rcPose
  refine ⟨?_,?_,?_⟩
  · intro i h
    rw [rA,rHead]
    exact ((texActualDetectorFixedShortLowHighFactors hp ha hA).1 _ _ (orderProtected _)).trans (short i h)
  · intro i h
    rw [rA,rHead]
    unfold texActualRetainedOriginReadMaterial
    rw [(texActualMovingStageObserversHeldMaterial hN hw ha hA hp _ _ (orderProtected _)).2.1]
    exact origin i h
  · intro i h
    rw [rA,rHead,(texActualMovingStageObserversHeldMaterial hN hw ha hA hp _ _ (orderProtected _)).2.1]
    exact whole i h

end TwoTapes.Physical.Preparation
