module
public import WindowTexActualMovingStageObserversMaterial
public import WindowTexActualDetectorSelectedShortObserverFactors
public import WindowTexActualInitialLaneFinalAChartMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The native current whole navigation alphabet, including low
and edge (not just high), is preserved through actual physical
initial lane writes. Each actual broadcast paints the selected
short ruler on later slots, and subsequent protected writers
retain precisely that physical short chart. This prepares the
real moving entrance, without inferring a ruler from a pose. -/
theorem texActualInitialLaneFinalNavAndLaterShortMaterial {a p : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (A1 : Int) (K N m : Nat)
    (before order reflected broadcast advanced incoming cleared staged final : Int→Fin (TexActualSuccessShiftA p a))
    (orderHeld : ∀ z,texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (order z)=texEpochIncomingSlotProtected hp (before z))
    (reflectRaw : ∀ z,stationarySlotOld (by decide : 0<2) (reflected z)=stationarySlotOld (by decide : 0<2) (order z))
    (broadcastNav : ∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (broadcast z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (reflected z))
    (broadcastShort : ∀ j<N,∀ i<m,texActualDetectorFixedShortRead hp ha hA (broadcast
      (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)))=rulerTwoBits (decide (i=0)) (decide (i+1=m)))
    (highEcho : advanced=broadcast)
    (incomingHeld : ∀ z,texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (incoming z)=texEpochIncomingSlotProtected hp (advanced z))
    (clearEcho : cleared=incoming)
    (stageHeld : ∀ z,texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (staged z)=texEpochIncomingSlotProtected hp (cleared z))
    (backEcho : final=staged) :
    (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (final z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (before z)) ∧
    (∀ j<N,∀ i<m,texActualDetectorFixedShortRead hp ha hA (final
      (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)))=rulerTwoBits (decide (i=0)) (decide (i+1=m))) := by
  have finalHeld (z : Int) : texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (final z)=
      texEpochIncomingSlotProtected hp (broadcast z) := by
    rw [backEcho,stageHeld,clearEcho,incomingHeld,highEcho]
  refine ⟨?_,?_⟩
  · intro z
    have rawNav : texActualMovingStageNavReadMaterial hN hw ha hA hp (reflected z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (order z) := by
      unfold texActualMovingStageNavReadMaterial
      rw [reflectRaw]
    exact (texActualMovingStageObserversHeldMaterial hN hw ha hA hp _ _ (finalHeld z)).2.1.trans
      ((broadcastNav z).trans (rawNav.trans (texActualMovingStageObserversHeldMaterial hN hw ha hA hp _ _ (orderHeld z)).2.1))
  · intro j hj i hi
    have h:=texActualDetectorFixedShortReadFactors hp ha hA _ _ (finalHeld (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)))
    exact h.trans (broadcastShort j hj i hi)

end TwoTapes.Physical.Preparation
