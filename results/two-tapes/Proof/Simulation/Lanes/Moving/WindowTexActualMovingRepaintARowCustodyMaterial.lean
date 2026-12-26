module
public import WindowTexOriginalActualMovingFullReturnTable
public import WindowTexActualMovingARowObserverMaterial
public import WindowTexActualAllMovingIncomingProtectedRowsMaterial
public import WindowTexActualMovingReturnedWholePutMaterial
public import WindowTexActualMovingReturnWholeReauthorPutMaterial
public import WindowTexActualMovingNextSlotShortPutMaterial
public import WindowTexActualSuccessShiftCapPairMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualMovingSlotKNavARowObserverMaterial {a b:Nat}{V:Type}
    (K:Nat)(put:Fin a→Bool→Bool→Fin a)(lo hi:Fin b→Bool)(obs:Fin a→V)
    (held:∀ w l h,obs (put w l h)=obs w):
    TexActualARowObserverMaterial (texSlotKNavTable K put lo hi) obs:=by
  intro q x y
  unfold texSlotKNavTable
  split
  · dsimp only
    unfold texSlotNavPaintPassTable
    exact held _ _ _
  · rfl

theorem texActualMovingRepaintParkedRowsMaterial {a b:Nat}{V:Type}
    (lo:Fin a→Bool)(hi:Fin b→Bool)(obs:Fin a→V):
    TexActualARowObserverMaterial
      (phaseSpliceTable (texOriginalWritebackParkedALeftTable (b:=b) lo)
        (texOriginalRetainedSeekParentRight (a:=a) hi) (1:Fin 2) (0:Fin 2)) obs:=by
  apply texActualARowObserverSpliceMaterial
  · intro q x y
    unfold texOriginalWritebackParkedALeftTable nestedExchangeTable texOriginalWritebackParkedBLeftTable
    repeat' first | rfl | split
  · intro q x y
    unfold texOriginalRetainedSeekParentRight
    repeat' first | rfl | split

theorem texActualMovingRepaintARowCustodyMaterial {K p a b:Nat}
    (h0:0<a)(hN:0<ConsumedPackedB a)(hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))(hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p)(loB hiB:Fin b→Bool):
    let obs:=fun w:Fin (TexActualSuccessShiftA p a)=>consumedPackedKeepB h0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    TexActualARowObserverMaterial (texOriginalActualMovingRepaintTable (K:=K) h0 hN hw ha hA hp loB hiB) obs:=by
  intro obs
  unfold texOriginalActualMovingRepaintTable
  apply texActualARowObserverSpliceMaterial
  · apply texActualARowObserverSpliceMaterial
    · intro q x y
      unfold texOriginalLateDirectTwoPaidBackToShortHigh
      repeat' first | rfl | split
    · apply texActualARowObserverSpliceMaterial
      · apply texActualARowObserverSpliceMaterial
        · apply texActualMovingSlotKNavARowObserverMaterial
          intro w l h
          exact (texActualMovingReturnWholeReauthorPutFieldsMaterial h0 hN hw ha hA hp false w l h).1
        · exact texActualMovingRepaintParkedRowsMaterial _ _ obs
      · apply texActualARowObserverSpliceMaterial
        · apply texActualMovingSlotKNavARowObserverMaterial
          intro w l h
          exact congrArg (consumedPackedKeepB h0) (texActualMovingNextSlotShortPutFieldsMaterial hN hw ha hA hp w l h).1
        · exact texActualMovingRepaintParkedRowsMaterial _ _ obs
  · intro q x y
    unfold texParentTwoStepBIngress
    repeat' first | rfl | split

theorem texActualMovingFreshCapARowCustodyMaterial {p a b:Nat}
    (h0:0<a)(hN:0<ConsumedPackedB a)(hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))(hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p)(loB hiB:Fin b→Bool)(slotLow:Fin (TexActualSuccessShiftA p a)→Bool):
    let obs:=fun w:Fin (TexActualSuccessShiftA p a)=>consumedPackedKeepB h0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    TexActualARowObserverMaterial (texOriginalActualMovingFreshCapTable loB hiB slotLow) obs:=by
  intro obs
  have capHeld (w:Fin (TexActualSuccessShiftA p a))(v:Bool):obs (texEpochSlotOneWindowCapPut w v)=obs w:=by
    unfold obs texActualMovingStageNavReadMaterial
    rw [(texEpochSlotOneWindowCapPutFields w v).2]
  unfold texOriginalActualMovingFreshCapTable
  apply texActualARowObserverSpliceMaterial
  · apply texActualARowObserverSpliceMaterial
    · intro q x y
      unfold texOriginalLateDirectTwoPaidBackToShortHigh
      repeat' first | rfl | split
    · apply texActualARowObserverSpliceMaterial
      · apply texActualMovingSlotKNavARowObserverMaterial
        intro w _ _
        exact capHeld w false
      · intro q x y
        unfold texOriginalDirectFinishFreshRecordHigh
        split
        · rfl
        · split
          · exact capHeld x true
          · rfl
  · apply texActualARowObserverSpliceMaterial
    · intro q x y
      unfold texOriginalWritebackParkedALeftTable nestedExchangeTable texOriginalWritebackParkedBLeftTable
      repeat' first | rfl | split
    · intro q x y
      unfold texParentTwoStepBIngress
      repeat' first | rfl | split

end TwoTapes.Physical.Preparation
