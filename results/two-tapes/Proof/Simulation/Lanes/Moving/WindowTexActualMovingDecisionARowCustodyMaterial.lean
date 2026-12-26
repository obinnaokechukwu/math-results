module
public import WindowTexOriginalActualMovingLastDecisionTable
public import WindowTexActualMovingARowObserverMaterial
public import WindowTexActualAllMovingIncomingProtectedRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualMovingStickySpliceARowObserverMaterial {n m a b:Nat}{V:Type}
    (old:Table n a b)(next:Table m a b)(fail pass:Fin n)(fal pal:Fin m)
    (obs:Fin a→V)(oldHeld:TexActualARowObserverMaterial old obs)(nextHeld:TexActualARowObserverMaterial next obs):
    TexActualARowObserverMaterial (texOriginalActualFitStickySplice old next fail pass fal pal) obs:=by
  intro q x y
  unfold texOriginalActualFitStickySplice
  split
  · dsimp only
    split
    · exact nextHeld _ _ _
    · split
      · exact nextHeld _ _ _
      · exact oldHeld _ _ _
  · exact nextHeld _ _ _

theorem texActualMovingDecisionARowCustodyMaterial {a b r k raw:Nat}
    (F:TexSlotCounterLens (TexEpochRecordGuideSize r*b) raw)
    (D:(Fin (k+1)→Bool)≃Fin r)(hg:0<r)(lane:Fin k)
    (guide:Fin (TexEpochRecordGuideSize r*b)→Bool):
    TexActualARowObserverMaterial (texOriginalActualMovingLastDecisionTable (a:=a) F D hg lane guide) id:=by
  unfold texOriginalActualMovingLastDecisionTable
  apply texActualMovingStickySpliceARowObserverMaterial
  · repeat' apply texActualARowObserverSpliceMaterial
    all_goals first
      | intro q x y; unfold texOriginalActualShiftRetainedCueRows; repeat' first | rfl | split
      | intro q x y; unfold texOriginalRetainedSeekParentRight; repeat' first | rfl | split
      | intro q x y; unfold texOriginalRetainedLeaveRightGuide; repeat' first | rfl | split
      | intro q x y; unfold texOriginalWritebackParkedBLeftTable; repeat' first | rfl | split
      | intro q x y; unfold texOriginalActualLastCounterReadRows; repeat' first | rfl | split
  · intro q x y
    unfold texOriginalActualCounterReturnBoth
    dsimp only
    have held:TexActualARowObserverMaterial
        (phaseSpliceTable (taggedSeekTable .b .reverse (fun _ : Fin a=>false) (fun w:Fin (TexEpochRecordGuideSize r*b)=>texEpochLaneGuideRead D hg w lane.castSucc))
          (texOriginalActualShiftRetainedCueRows (a:=a) (b:=b) D hg lane false) (1:Fin 2) (0:Fin 2)) id:=by
      apply texActualARowObserverSpliceMaterial
      · exact texActualMovingASeekObserverMaterial _ _ _ _ id
      · intro i w v
        unfold texOriginalActualShiftRetainedCueRows
        repeat' first | rfl | split
    exact held _ _ _

end TwoTapes.Physical.Preparation
