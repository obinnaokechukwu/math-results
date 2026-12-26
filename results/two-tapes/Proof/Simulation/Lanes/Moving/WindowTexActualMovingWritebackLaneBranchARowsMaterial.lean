module
public import WindowTexActualMovingEmittedGateRowsMaterial
public import WindowTexActualAllMovingWritebackTableMaterial
public import WindowTexActualAllMovingIncomingProtectedRowsMaterial
public import WindowTexActualMovingStageObserversMaterial
public import WindowTexActualMovingReturnBRowObserverMaterial
public import WindowTexActualHeaderDigitObserverFactorsMaterial
public import WindowTexActualEmittedStationaryLaneMirrorHeldMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal 51-mode signed writeback branch, per-row original
navigation and independent original B header preservation. -/
theorem texActualMovingWritebackLaneBranchARowsOfWriterMaterial {p a b k g r:Nat}{V:Type}
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g) (lane:Fin k) (reverse:Bool)
    (Aobs:Fin (TexActualSuccessShiftA p a)→V)
    (putHeld:∀ w:Fin (TexActualSuccessShiftA p a),∀ v:Fin g×Bool,Aobs (texEpochIncomingSlotPut hp E lane w v)=Aobs w):
    let T:=texActualMovingWritebackLaneBranchTableMaterial h0 hN hw ha hA hp hd hh hr hg D E lane reverse
    TexActualARowObserverMaterial T Aobs := by
  intro T
  have aGate (low shi flag:Fin (TexActualSuccessShiftA p a)→Bool):
      TexActualARowObserverMaterial
        (texOriginalActualEmittedGateTable
          (texOriginalActualEmittedWriteTailTable (h:=TexActualDetectorDeepRawA a) hp hd hh hr (texEpochRecordGuidePos hg) E lane
            (texWindowTemplateBMotion reverse) low shi) texOriginalActualEmittedWriteTailDone flag) Aobs:=by
    intro q x y
    exact congrArg Aobs (@texActualMovingEmittedGateARowsMaterial p a b r k g hp hd hh hr hg E lane (texWindowTemplateBMotion reverse) low shi flag q x y)
  unfold T texActualMovingWritebackLaneBranchTableMaterial
  repeat' apply texActualARowObserverSpliceMaterial
  all_goals first
    | exact aGate _ _ _
    | exact texActualMovingASeekObserverMaterial _ _ _ _ _
    | exact texActualMovingARulerObserverMaterial _ _ _ _ _
    | (intro q x y; unfold texOriginalActualRetainedLeaveLocalWLeft; split <;> rfl)
    | (intro q x y; unfold texOriginalResumeNextSlotLowTable; repeat' first | rfl | split)
    | (intro q x y; unfold texOriginalActualStationaryEdgeTable; split <;> rfl)
    | (intro q x y; unfold texOriginalActualRetainedLeaveStationaryEdge; split <;> rfl)
    | (intro q x y; unfold texActualDetectorSignedCaptureTable; split; exact putHeld _ _; rfl)
    | (intro q x y; unfold texEpochInitialWindowDepositSignedTable; split <;> rfl)
    | (intro q x y; unfold texOriginalActualRetainedEdgeRewindTable; split <;> rfl)
    | (intro q x y; unfold texOriginalActualShiftChildRightSeek; repeat' first | rfl | split)


/-- Literal 51-mode signed writeback branch, per-row original
navigation and independent original B header preservation. -/
theorem texActualMovingWritebackLaneBranchARowsMaterial {p a b k g r:Nat}
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g) (lane:Fin k) (reverse:Bool):
    let T:=texActualMovingWritebackLaneBranchTableMaterial h0 hN hw ha hA hp hd hh hr hg D E lane reverse
    TexActualARowObserverMaterial T (texActualMovingStageNavReadMaterial hN hw ha hA hp) := by
  intro T
  let Aobs:Fin (TexActualSuccessShiftA p a)→Fin (ConsumedPackedB a):=@texActualMovingStageNavReadMaterial p a hN hw ha hA hp
  have putHeld(w:Fin (TexActualSuccessShiftA p a))(v:Fin g×Bool):Aobs (texEpochIncomingSlotPut hp E lane w v)=Aobs w:=
    (texActualMovingStageObserversHeldMaterial hN hw ha hA hp _ _ (texEpochIncomingSlotPutFields hp E lane w v).1).2.1
  exact texActualMovingWritebackLaneBranchARowsOfWriterMaterial h0 hN hw ha hA hp hd hh hr hg D E lane reverse Aobs putHeld

end TwoTapes.Physical.Preparation
