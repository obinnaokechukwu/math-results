module
public import WindowTexActualAllMovingReturnMirrorRowsMaterial
public import WindowTexActualMovingARowObserverMaterial
public import WindowTexActualAllMovingIncomingProtectedRowsMaterial
public import WindowTexOriginalActualMovingFullReturnTable
public import WindowTexActualMovingRepaintARowCustodyMaterial
public import WindowTexActualMovingReturnedWholePutMaterial
public import WindowTexActualMovingReturnWholeReauthorPutMaterial
public import WindowTexActualMovingNextSlotShortPutMaterial
public import WindowTexActualSuccessShiftCapPairMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualMovingReturnBranchARowCustodyMaterial {p a b k g r:Nat}
    (hp:0<p)(hd:0<2*(p*(UnitRulerB b)))(hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r)(E:Fin p≃TexOriginalLogicalRecord k g)
    (lane:Fin k)(reverse:Bool)(slotLow:Fin (TexActualSuccessShiftA p a)→Bool):
    TexActualARowObserverMaterial (texOriginalActualOrientedReturnBranchTable hp hd hh hr hg D E lane reverse slotLow) id:=by
  unfold texOriginalActualOrientedReturnBranchTable
  apply texActualARowObserverSpliceMaterial
  · apply texActualARowObserverSpliceMaterial
    · apply texActualARowObserverSpliceMaterial
      · exact texActualMovingASeekObserverMaterial _ _ _ _ id
      · intro q x y
        unfold texOriginalActualShiftRetainedCueRows
        split <;> rfl
    · intro q x y
      unfold texEpochInitialWindowDepositSignedTable
      split <;> rfl
  · apply texActualARowObserverSpliceMaterial
    · exact texActualMovingARulerObserverMaterial slotLow .left .stay false id
    · intro q x y
      unfold texOriginalActualRetainedEdgeRewindTable
      split <;> rfl

theorem texActualMovingReturnLaneARowCustodyMaterial {p a b k g r:Nat}
    (hp:0<p)(hd:0<2*(p*(UnitRulerB b)))(hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r)(E:Fin p≃TexOriginalLogicalRecord k g)
    (lane:Fin k)(low high slotLow:Fin (TexActualSuccessShiftA p a)→Bool):
    TexActualARowObserverMaterial (texOriginalActualMovingReturnLaneTable hp hd hh hr hg D E lane low high slotLow) id:=by
  unfold texOriginalActualMovingReturnLaneTable
  apply texActualARowObserverSpliceMaterial
  · apply texActualARowObserverSpliceMaterial
    · apply texActualARowObserverSpliceMaterial
      · apply texActualARowObserverSpliceMaterial
        · apply texActualARowObserverSpliceMaterial
          · exact texActualMovingASweepObserverMaterial low high .right .stay true false id
          · exact texActualMovingASweepObserverMaterial low high .right .stay true false id
        · intro q x y
          unfold texOriginalSignReserveFixedWalk
          split <;> rfl
      · intro q x y
        unfold texOriginalActualSignReadRows
        split <;> rfl
    · exact texActualMovingReturnBranchARowCustodyMaterial hp hd hh hr hg D E lane false slotLow
  · exact texActualMovingReturnBranchARowCustodyMaterial hp hd hh hr hg D E lane true slotLow

theorem texActualAllMovingReturnARowCustodyMaterial {p a b k g r:Nat} (hk:0<k)
    (hp:0<p)(hd:0<2*(p*(UnitRulerB b)))(hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r)(E:Fin p≃TexOriginalLogicalRecord k g)
    (low high slotLow:Fin (TexActualSuccessShiftA p a)→Bool):
    TexActualARowObserverMaterial (texOriginalActualAllMovingReturnTable hk hp hd hh hr hg D E low high slotLow) id:=by
  unfold texOriginalActualAllMovingReturnTable
  apply texActualARowObserverFixedPrefixMaterial
  intro lane
  unfold texOriginalActualMovingReturnPaddedLane
  apply texActualARowObserverPadTwoMaterial
  exact texActualMovingReturnLaneARowCustodyMaterial hp hd hh hr hg D E lane low high slotLow

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual complete code2 body, all A writes (whole/short/cap repaint,
returned tuple readback) preserve the original deepest permanent A
word; all seek and oriented return lanes echo A. This is a row theorem,
hence it is valid at every actual prefix, not just the endpoint. -/
theorem texActualMovingFullReturnARowCustodyMaterial {K p a b k g r:Nat} (hk:0<k)
    (h0:0<a)(hN:0<ConsumedPackedB a)(hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))(hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p)(hd:0<2*(p*(UnitRulerB b)))(hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r)(E:Fin p≃TexOriginalLogicalRecord k g)
    (loB hiB:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool):
    let obs:=fun w:Fin (TexActualSuccessShiftA p a)=>consumedPackedKeepB h0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    TexActualARowObserverMaterial
      (texOriginalActualMovingFullReturnTable (K:=K) hk h0 hN hw ha hA hp hd hh hr hg D E loB hiB) obs :=by
  intro obs
  have readHeld (w:Fin (TexActualSuccessShiftA p a))(v:Fin p):obs (texActualMovingReturnedWholePutMaterial hp w v)=obs w:=by
    exact congrArg (consumedPackedKeepB h0)
      (texActualMovingStageObserversHeldMaterial hN hw ha hA hp _ _ (texActualMovingReturnedWholePutFieldsMaterial hp E w v).1).2.1
  have allHeld:TexActualARowObserverMaterial
      (texOriginalActualAllMovingReturnTable hk hp hd hh hr hg D E
        (fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w))
        (fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w))
        (fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w)))) obs:=by
    have held:=texActualAllMovingReturnARowCustodyMaterial hk hp hd hh hr hg D E
      (fun w:Fin (TexActualSuccessShiftA p a)=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w))
      (fun w:Fin (TexActualSuccessShiftA p a)=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w))
      (fun w:Fin (TexActualSuccessShiftA p a)=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w)))
    intro q x y
    exact congrArg obs (held q x y)
  unfold texOriginalActualMovingFullReturnTable
  apply texActualARowObserverSpliceMaterial
  · unfold texOriginalActualMovingReturnReadbackTable texOriginalActualMovingReturnInitialReanchorTable
    apply texActualARowObserverSpliceMaterial
    · apply texActualARowObserverSpliceMaterial
      · apply texActualARowObserverSpliceMaterial
        · exact texActualMovingRepaintARowCustodyMaterial (K:=K) h0 hN hw ha hA hp loB hiB
        · exact texActualMovingFreshCapARowCustodyMaterial h0 hN hw ha hA hp loB hiB _
      · unfold texActualMovingReadbackAfterHeaderTableMaterial
        apply texActualARowObserverTwinSpliceMaterial
        · intro q x y; unfold texActualMovingReinstallHeaderBranchTableMaterial; repeat' first | rfl | split
        · intro q x y
          unfold texActualMovingReturnedReadbackTableMaterial
          split
          · exact readHeld _ _
          · rfl
    · apply texActualARowObserverSpliceMaterial
      · exact texActualMovingASeekObserverMaterial _ _ _ _ obs
      · apply texActualARowObserverSpliceMaterial
        · exact texActualMovingARulerObserverMaterial _ .left .stay false obs
        · intro q x y
          unfold texOriginalActualRetainedEdgeRewindTable
          split <;> rfl
  · exact allHeld

end TwoTapes.Physical.Preparation
