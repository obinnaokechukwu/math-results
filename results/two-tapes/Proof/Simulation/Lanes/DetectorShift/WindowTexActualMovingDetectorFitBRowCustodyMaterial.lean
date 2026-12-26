module
public import WindowTexActualDetectorAllFitTable
public import WindowTexActualMovingReturnBRowObserverMaterial
public import WindowTexActualAllMovingIncomingProtectedRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualMovingBRowObserverStickySpliceMaterial {n m a b:Nat}{V:Type}
    (old:Table n a b)(next:Table m a b)(fail pass:Fin n)(fl pl:Fin m)(obs:Fin b→V)
    (oldHeld:TexActualBRowObserverMaterial old obs)(nextHeld:TexActualBRowObserverMaterial next obs):
    TexActualBRowObserverMaterial (texOriginalActualFitStickySplice old next fail pass fl pl) obs:= by
  intro q x y
  unfold texOriginalActualFitStickySplice
  split
  · dsimp only
    split
    · exact nextHeld fl x y
    · split
      · exact nextHeld pl x y
      · exact oldHeld _ x y
  · exact nextHeld _ x y

/-- Every literal detector lane preserves the entire old raw B word.
Only outer stationary guide bits are cleared or stamped. -/
theorem texActualMovingDetectorFitLaneBRowCustodyMaterial {p a b k g r:Nat}
    (hp:0<p)(hd:0<2*(p*(UnitRulerB b)))(hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r)(E:Fin p≃TexOriginalLogicalRecord k g)(lane:Fin k)
    (low high:Fin (TexActualSuccessShiftA p a)→Bool):
    TexActualBRowObserverMaterial (texActualDetectorFitLaneTable hp hd hh hr hg D E lane low high)
      (stationarySlotOld (texEpochRecordGuidePos hg)):= by
  unfold texActualDetectorFitLaneTable
  repeat' apply texActualBRowObserverSpliceMaterial
  all_goals first
    | (intro q x y; unfold taggedSeekTable; repeat' first | rfl | split)
    | (intro q x y; unfold signedRulerDriveTable; repeat' first | rfl | split)
    | (intro q x y; unfold texOriginalActualSavedLeftSeekRows; repeat' first | rfl | split)
    | (intro q x y; unfold texEpochClearSelectedStationaryGuideTable; split; exact (texEpochLaneGuidePutFields D hg y lane.castSucc false).2.2.2; rfl)
    | (intro q x y; unfold texActualDetectorSignedCaptureTable; split <;> rfl)
    | (intro q x y; unfold texOriginalWindowFitPrefixWalkRows; repeat' first | rfl | split)
    | (intro q x y; unfold texOriginalActualFitBoundaryRows; split; exact (texEpochLaneGuidePutFields D hg y lane.castSucc true).2.2.2; rfl)
    | (intro q x y; unfold texOriginalActualFitLiteralRows; repeat' first | rfl | split)

/-- All actual sticky fit lanes and their precise producing retags
preserve the raw B old word at every row. Retagging changes only finite control. -/
theorem texActualMovingDetectorAllFitBRowCustodyMaterial {p a b k g r:Nat} (hk:0<k)
    (hp:0<p)(hd:0<2*(p*(UnitRulerB b)))(hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r)(E:Fin p≃TexOriginalLogicalRecord k g)
    (low high:Fin (TexActualSuccessShiftA p a)→Bool):
    TexActualBRowObserverMaterial (texActualDetectorAllFitTable hk hp hd hh hr hg D E low high)
      (stationarySlotOld (texEpochRecordGuidePos hg)):= by
  let banks:=fun l:Fin k=>texOriginalActualFitStickyLane (texActualDetectorFitLaneTable hp hd hh hr hg D E l low high)
  have lane (l:Fin k):TexActualBRowObserverMaterial (banks l) (stationarySlotOld (texEpochRecordGuidePos hg)):= by
    have held:=texActualMovingDetectorFitLaneBRowCustodyMaterial hp hd hh hr hg D E l low high
    intro q x y
    unfold banks texOriginalActualFitStickyLane
    split
    · exact held _ x y
    · rfl
  have fold (n:Nat)(hn:n<k):TexActualBRowObserverMaterial
      (texOriginalActualFitStickyPrefixTable banks n hn) (stationarySlotOld (texEpochRecordGuidePos hg)):= by
    induction n with
    | zero =>
      unfold texOriginalActualFitStickyPrefixTable
      exact lane ⟨0,hn⟩
    | succ n ih =>
      rw [texOriginalActualFitStickyPrefixTable]
      exact texActualMovingBRowObserverStickySpliceMaterial _ _ _ _ _ _ _ (ih (by omega)) (lane ⟨n+1,hn⟩)
  unfold texActualDetectorAllFitTable
  exact fold (k-1) (by omega)

end TwoTapes.Physical.Preparation
