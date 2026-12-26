module
public import WindowTexActualMovingEmittedGateRowsMaterial
public import WindowTexActualAllMovingWritebackTableMaterial
public import WindowTexActualAllMovingIncomingProtectedRowsMaterial
public import WindowTexActualMovingStageObserversMaterial
public import WindowTexActualMovingReturnBRowObserverMaterial
public import WindowTexActualHeaderDigitObserverFactorsMaterial
public import WindowTexActualEmittedStationaryLaneMirrorHeldMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualMovingWritebackLaneBranchARowsMaterial
public import WindowTexActualMovingEndingOtherPostRowsMaterial
public import WindowTexActualR6PostBankDescriptorMaterial
public import WindowTexActualMovingARowObserverMaterial
public import WindowTexActualConcreteCountdownNormalizedObserversMaterial
public import WindowTexActualDetectorAllFitTable

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal 51-mode signed writeback branch, per-row original
navigation and independent original B header preservation. -/
theorem texActualMovingWritebackLaneBranchBRowsMaterial {p a b k g r:Nat}
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g) (lane:Fin k) (reverse:Bool):
    let T:=texActualMovingWritebackLaneBranchTableMaterial h0 hN hw ha hA hp hd hh hr hg D E lane reverse
    TexActualBRowObserverMaterial T (texActualHeaderDigitObserveMaterial hd hr (texEpochRecordGuidePos hg)) := by
  intro T
  unfold T texActualMovingWritebackLaneBranchTableMaterial
  repeat' apply texActualBRowObserverSpliceMaterial
  all_goals first
    | exact texActualMovingEmittedGateHeaderRowsMaterial hp hd hh hr hg E lane (texWindowTemplateBMotion reverse) _ _ _
    | (intro q x y; unfold taggedSeekTable; repeat' first | rfl | split)
    | (intro q x y; unfold signedRulerDriveTable; repeat' first | rfl | split)
    | (intro q x y; unfold texOriginalActualRetainedLeaveLocalWLeft; split <;> rfl)
    | (intro q x y; unfold texOriginalResumeNextSlotLowTable; repeat' first | rfl | split)
    | (intro q x y; unfold texOriginalActualStationaryEdgeTable; split; exact texActualHeaderDigitRawFactorMaterial hd hr (texEpochRecordGuidePos hg) _ _ (texEpochLaneGuidePutFields D hg y (Fin.last k) _).2.2.2; rfl)
    | (intro q x y; unfold texOriginalActualRetainedLeaveStationaryEdge; split <;> rfl)
    | (intro q x y; unfold texActualDetectorSignedCaptureTable; split <;> rfl)
    | (intro q x y; unfold texEpochInitialWindowDepositSignedTable; split; exact texActualHeaderDigitMirrorControlFactorMaterial hp hd hh hr (texEpochRecordGuidePos hg) _ _ (texEpochInitialWindowDepositWordFields hp hd hh hr E lane hg y _).2.1; rfl)
    | (intro q x y; unfold texOriginalActualRetainedEdgeRewindTable; split <;> rfl)
    | (intro q x y; unfold texOriginalActualShiftChildRightSeek; repeat' first | rfl | split)


end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal 51-mode signed writeback branch, per-row original
navigation and independent original B header preservation. -/
theorem texActualMovingWritebackLaneBranchRowCustodyMaterial {p a b k g r:Nat}
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g) (lane:Fin k) (reverse:Bool):
    let T:=texActualMovingWritebackLaneBranchTableMaterial h0 hN hw ha hA hp hd hh hr hg D E lane reverse
    TexActualARowObserverMaterial T (texActualMovingStageNavReadMaterial hN hw ha hA hp) ∧
    TexActualBRowObserverMaterial T (texActualHeaderDigitObserveMaterial hd hr (texEpochRecordGuidePos hg)) := by
  exact ⟨texActualMovingWritebackLaneBranchARowsMaterial h0 hN hw ha hA hp hd hh hr hg D E lane reverse,
    texActualMovingWritebackLaneBranchBRowsMaterial h0 hN hw ha hA hp hd hh hr hg D E lane reverse⟩

/-- The same 51-mode row observers survive the actual sign prefix,
both literal sign branches, padding and fixed all-lane concatenation. -/
theorem texActualAllMovingWritebackRowCustodyMaterial {p a b k g r:Nat} (hk:0<k)
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g):
    let T:=texOriginalActualAllMovingWritebackTable hk h0 hN hw ha hA hp hd hh hr hg D E
    TexActualARowObserverMaterial T (texActualMovingStageNavReadMaterial hN hw ha hA hp) ∧
    TexActualBRowObserverMaterial T (texActualHeaderDigitObserveMaterial hd hr (texEpochRecordGuidePos hg)) := by
  intro T
  let Aobs:=texActualMovingStageNavReadMaterial hN hw ha hA hp
  let Bobs:=texActualHeaderDigitObserveMaterial hd hr (texEpochRecordGuidePos hg)
  have laneA(l:Fin k):TexActualARowObserverMaterial
      (texOriginalActualMovingWritebackLaneTable h0 hN hw ha hA hp hd hh hr hg D E l) Aobs:=by
    unfold texOriginalActualMovingWritebackLaneTable signedRulerSweepPair
    repeat' first
      | exact (texActualMovingWritebackLaneBranchRowCustodyMaterial h0 hN hw ha hA hp hd hh hr hg D E l _).1
      | apply texActualARowObserverSpliceMaterial
    all_goals first
      | exact texActualMovingARulerObserverMaterial _ _ _ _ _
      | (intro q x y; unfold texOriginalSignReserveFixedWalk; repeat' first | rfl | split)
      | (intro q x y; unfold texOriginalActualSignReadRows; repeat' first | rfl | split)
  have laneB(l:Fin k):TexActualBRowObserverMaterial
      (texOriginalActualMovingWritebackLaneTable h0 hN hw ha hA hp hd hh hr hg D E l) Bobs:=by
    unfold texOriginalActualMovingWritebackLaneTable signedRulerSweepPair
    repeat' first
      | exact (texActualMovingWritebackLaneBranchRowCustodyMaterial h0 hN hw ha hA hp hd hh hr hg D E l _).2
      | apply texActualBRowObserverSpliceMaterial
    all_goals first
      | (intro q x y; unfold signedRulerDriveTable; repeat' first | rfl | split)
      | (intro q x y; unfold texOriginalSignReserveFixedWalk; repeat' first | rfl | split)
      | (intro q x y; unfold texOriginalActualSignReadRows; repeat' first | rfl | split)
  have paddedA(l:Fin k):TexActualARowObserverMaterial
      (texOriginalActualMovingWritebackPaddedLane h0 hN hw ha hA hp hd hh hr hg D E l) Aobs:=
    texActualARowObserverPadTwoMaterial _ _ _ _ Aobs (laneA l)
  have paddedB(l:Fin k):TexActualBRowObserverMaterial
      (texOriginalActualMovingWritebackPaddedLane h0 hN hw ha hA hp hd hh hr hg D E l) Bobs:=
    texActualBRowObserverPadTwoMaterial _ _ _ _ Bobs (laneB l)
  constructor
  · unfold T texOriginalActualAllMovingWritebackTable
    exact texActualARowObserverFixedPrefixMaterial _ _ _ _ Aobs paddedA (k-1) (by omega)
  · unfold T texOriginalActualAllMovingWritebackTable
    exact texActualBRowObserverFixedPrefixMaterial _ _ _ _ Bobs paddedB (k-1) (by omega)

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualMovingEndingDescriptorRowsMaterial {q p a b k g r:Nat} (hk:0<k)
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g)
    (W:TexActualR6CoreWidthsMaterial)(width:W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (id:Fin 9)(nonzero:id≠0):
    let C:=texActualR6ConcreteMovingPostBanksMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E
    let Aobs:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    let Bobs:=texActualHeaderDigitObserveMaterial hd hr (texEpochRecordGuidePos hg)
    TexActualEndingPostRowCustodyMaterial (texActualR6PostBankDescriptorMaterial (q:=q) W width C id).bank Aobs Bobs := by
  intro C Aobs Bobs
  obtain ⟨flag,last,reset,wall,decision,failed,home⟩:=
    texActualMovingEndingOtherPostRowsMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E
  have wb:=texActualAllMovingWritebackRowCustodyMaterial hk h0 hN hw ha hA hp hd hh hr hg D E
  have vals:id.val=1∨id.val=2∨id.val=3∨id.val=4∨id.val=5∨id.val=6∨id.val=7∨id.val=8:=by
    have ne:id.val≠0:=fun eq=>nonzero (Fin.ext eq)
    have bound:=id.isLt
    omega
  rcases vals with h|h|h|h|h|h|h|h
  · have eq:id=(1:Fin 9):=Fin.ext h
    subst id
    exact flag
  · have eq:id=(2:Fin 9):=Fin.ext h
    subst id
    exact last
  · have eq:id=(3:Fin 9):=Fin.ext h
    subst id
    exact reset
  · have eq:id=(4:Fin 9):=Fin.ext h
    subst id
    exact wall
  · have eq:id=(5:Fin 9):=Fin.ext h
    subst id
    exact wb
  · have eq:id=(6:Fin 9):=Fin.ext h
    subst id
    exact decision
  · have eq:id=(7:Fin 9):=Fin.ext h
    subst id
    exact failed
  · have eq:id=(8:Fin 9):=Fin.ext h
    subst id
    exact home

end TwoTapes.Physical.Preparation
