module
public import WindowTexActualDetectorAllFitTable
public import WindowTexActualAllMovingIncomingProtectedRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualMovingARowObserverStickySpliceMaterial {n m a b:Nat}{V:Type}
    (old:Table n a b)(next:Table m a b)(fail pass:Fin n)(fl pl:Fin m)(obs:Fin a→V)
    (oldHeld:TexActualARowObserverMaterial old obs)(nextHeld:TexActualARowObserverMaterial next obs):
    TexActualARowObserverMaterial (texOriginalActualFitStickySplice old next fail pass fl pl) obs:=by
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

/-- Every literal detector lane row preserves the complete protected
A field. The only non-echo A operation restores the selected
incoming glyph; this is the native protected writer. -/
theorem texActualMovingDetectorFitLaneARowCustodyMaterial {p a b k g r:Nat}
    (hp:0<p)(hd:0<2*(p*(UnitRulerB b)))(hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r)(E:Fin p≃TexOriginalLogicalRecord k g)(lane:Fin k)
    (low high:Fin (TexActualSuccessShiftA p a)→Bool):
    TexActualARowObserverMaterial (texActualDetectorFitLaneTable hp hd hh hr hg D E lane low high)
      (texEpochIncomingSlotProtected hp):=by
  unfold texActualDetectorFitLaneTable
  repeat' apply texActualARowObserverSpliceMaterial
  all_goals first
    | exact texActualMovingASeekObserverMaterial _ _ _ _ _
    | exact texActualMovingARulerObserverMaterial _ _ _ _ _
    | (intro q x y; unfold texOriginalActualSavedLeftSeekRows; repeat' first | rfl | split)
    | (intro q x y; unfold texEpochClearSelectedStationaryGuideTable; split <;> rfl)
    | (intro q x y; unfold texActualDetectorSignedCaptureTable; split; exact (texEpochIncomingSlotPutFields hp E lane x _).1; rfl)
    | (intro q x y; unfold texOriginalWindowFitPrefixWalkRows; repeat' first | rfl | split)
    | (intro q x y; unfold texOriginalActualFitBoundaryRows; repeat' first | rfl | split)
    | (intro q x y; unfold texOriginalActualFitLiteralRows; repeat' first | rfl | split)

/-- All actual sticky fit lanes and their precise producing retags
preserve A at every row. Retagging changes only finite control. -/
theorem texActualMovingDetectorAllFitARowCustodyMaterial {p a b k g r:Nat} (hk:0<k)
    (hp:0<p)(hd:0<2*(p*(UnitRulerB b)))(hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r)(E:Fin p≃TexOriginalLogicalRecord k g)
    (low high:Fin (TexActualSuccessShiftA p a)→Bool):
    TexActualARowObserverMaterial (texActualDetectorAllFitTable hk hp hd hh hr hg D E low high)
      (texEpochIncomingSlotProtected hp):=by
  let banks:=fun l:Fin k=>texOriginalActualFitStickyLane (texActualDetectorFitLaneTable hp hd hh hr hg D E l low high)
  have lane (l:Fin k):TexActualARowObserverMaterial (banks l) (texEpochIncomingSlotProtected hp):=by
    have held:=texActualMovingDetectorFitLaneARowCustodyMaterial hp hd hh hr hg D E l low high
    intro q x y
    unfold banks texOriginalActualFitStickyLane
    split
    · exact held _ x y
    · rfl
  have fold (n:Nat)(hn:n<k):TexActualARowObserverMaterial
      (texOriginalActualFitStickyPrefixTable banks n hn) (texEpochIncomingSlotProtected hp):=by
    induction n with
    | zero =>
      unfold texOriginalActualFitStickyPrefixTable
      exact lane ⟨0,hn⟩
    | succ n ih =>
      rw [texOriginalActualFitStickyPrefixTable]
      exact texActualMovingARowObserverStickySpliceMaterial _ _ _ _ _ _ _ (ih (by omega)) (lane ⟨n+1,hn⟩)
  unfold texActualDetectorAllFitTable
  exact fold (k-1) (by omega)

end TwoTapes.Physical.Preparation
