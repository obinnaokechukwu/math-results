module
public import WindowTexActualMovingARowObserverMaterial
public import WindowTexOriginalActualAllMovingSaverTable
public import WindowTexOriginalActualMovingFullEntryTable

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual saver and child-entry paid physical rows are A read-only:
the proof covers every literal local row, hence all measured prefixes. -/
theorem texActualMovingSaverARowsMaterial {p a b k g r:Nat}
    (hk:0<k) (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g)
    (lo hi:Fin (TexActualSuccessShiftA p a)→Bool) (filler:Fin g):
    TexActualARowObserverMaterial (texOriginalActualAllMovingSaverTable hk hp hd hh hr hg D E lo hi filler) id :=by
  unfold texOriginalActualAllMovingSaverTable
  apply texActualARowObserverFixedPrefixMaterial
  intro lane
  unfold texOriginalActualMovingSaverLaneTable
  repeat' apply texActualARowObserverSpliceMaterial
  all_goals intro q x y
  all_goals first
    | unfold signedRulerDriveTable; repeat' first | rfl | split
    | unfold texOriginalActualSavedLeftRows; repeat' first | rfl | split
    | unfold texOriginalFixedGuidePlaneOldTable texOriginalSaveIncomingLaneTable; repeat' first | rfl | split
    | unfold taggedSeekTable; repeat' first | rfl | split

theorem texActualMovingEntryARowsMaterial {p a b k g r:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g)
    (guide:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (slotLow:Fin (TexActualSuccessShiftA p a)→Bool):
    TexActualARowObserverMaterial (texOriginalActualMovingFullEntryTable hp hd hh hr hg D E guide slotLow) id :=by
  unfold texOriginalActualMovingFullEntryTable texOriginalActualMovingEntryTailPositiveTable texOriginalActualMovingEntryTailZeroTable
  repeat' apply texActualARowObserverSpliceMaterial
  all_goals intro q x y
  all_goals first
    | unfold texOriginalActualShiftChildRightSeek; repeat' first | rfl | split
    | unfold texOriginalActualMovingCrossToChild; repeat' first | rfl | split
    | unfold texOriginalActualMovingReturnCodeTable; repeat' first | rfl | split
    | unfold texActualMovingReinstallHeaderBranchTableMaterial; repeat' first | rfl | split
    | unfold texOriginalActualMovingWholeChildDepositTable; repeat' first | rfl | split
    | unfold signedRulerDriveTable; repeat' first | rfl | split
    | unfold taggedSeekTable; repeat' first | rfl | split
    | unfold texOriginalActualRetainedLeaveLocalWLeft; repeat' first | rfl | split

end TwoTapes.Physical.Preparation
