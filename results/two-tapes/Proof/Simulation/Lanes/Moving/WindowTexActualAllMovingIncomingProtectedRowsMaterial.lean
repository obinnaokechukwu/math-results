module
public import WindowTexActualMovingARowObserverMaterial
public import WindowTexActualMovingFixedIncomingTablesMaterial
public import WindowTexActualDetectorSelectedSignedCapture

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualMovingASeekObserverMaterial {a b:Nat}{V:Type}
    (side:SeekSide)(dir:CopyDirection)(stopA:Fin a→Bool)(stopB:Fin b→Bool)(obs:Fin a→V):
    TexActualARowObserverMaterial (taggedSeekTable side dir stopA stopB) obs:=by
  intro q x y
  unfold taggedSeekTable
  split
  · split <;> rfl
  · rfl

theorem texActualMovingARulerObserverMaterial {a b:Nat}{V:Type}
    (mark:Fin a→Bool)(ma mb:Motion)(last:Bool)(obs:Fin a→V):
    TexActualARowObserverMaterial (signedRulerDriveTable (b:=b) mark ma mb last) obs:=by
  intro q x y
  unfold signedRulerDriveTable
  split
  · split <;> rfl
  · rfl

theorem texActualMovingASweepObserverMaterial {a b:Nat}{V:Type}
    (lo hi:Fin a→Bool)(ma mb:Motion)(f g:Bool)(obs:Fin a→V):
    TexActualARowObserverMaterial (signedRulerSweepPair (b:=b) lo hi ma mb f g) obs:=by
  unfold signedRulerSweepPair
  apply texActualARowObserverSpliceMaterial
  · exact texActualMovingARulerObserverMaterial _ _ _ _ obs
  · exact texActualMovingARulerObserverMaterial _ _ _ _ obs

/-- Actual signed incoming branch writes only the one intended logical A
lane. Every paid row, including both signed read routes and terminal
retags, preserves the full original protected A payload. -/
theorem texActualMovingIncomingBranchProtectedRowsMaterial {p a b k g r:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g) (lane:Fin k) (reverse:Bool)
    (low high slotLow:Fin (TexActualSuccessShiftA p a)→Bool):
    TexActualARowObserverMaterial (texActualMovingOrientedIncomingBranchTableMaterial hp hd hh hr hg D E lane reverse low high slotLow)
      (texEpochIncomingSlotProtected hp):=by
  unfold texActualMovingOrientedIncomingBranchTableMaterial
  apply texActualARowObserverSpliceMaterial
  · apply texActualARowObserverSpliceMaterial
    · apply texActualARowObserverSpliceMaterial
      · apply texActualARowObserverSpliceMaterial
        · intro q x y
          unfold texActualSignReserveFixedWalkLeft
          split <;> rfl
        · apply texActualARowObserverSpliceMaterial
          · exact texActualMovingASweepObserverMaterial _ _ _ _ _ _ _
          · exact texActualMovingASweepObserverMaterial _ _ _ _ _ _ _
      · exact texActualMovingASeekObserverMaterial _ _ _ _ _
    · apply texActualARowObserverSpliceMaterial
      · apply texActualARowObserverSpliceMaterial
        · apply texActualARowObserverSpliceMaterial
          · exact texActualMovingASweepObserverMaterial _ _ _ _ _ _ _
          · exact texActualMovingASweepObserverMaterial _ _ _ _ _ _ _
        · intro q x y
          unfold texOriginalActualShiftRetainedCueRows
          split <;> rfl
      · intro q x y
        unfold texActualDetectorSignedCaptureTable
        split
        · exact (texEpochIncomingSlotPutFields hp E lane x _).1
        · rfl
  · apply texActualARowObserverSpliceMaterial
    · exact texActualMovingARulerObserverMaterial _ _ _ _ _
    · intro q x y
      unfold texActualMovingWHighRightRows
      split <;> rfl

theorem texActualMovingIncomingLaneProtectedRowsMaterial {p a b k g r:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g) (lane:Fin k)
    (low high slotLow:Fin (TexActualSuccessShiftA p a)→Bool):
    TexActualARowObserverMaterial (texActualMovingIncomingLaneTableMaterial hp hd hh hr hg D E lane low high slotLow)
      (texEpochIncomingSlotProtected hp):=by
  unfold texActualMovingIncomingLaneTableMaterial
  apply texActualARowObserverSpliceMaterial
  · apply texActualARowObserverSpliceMaterial
    · intro q x y
      unfold texEpochClearSelectedStationaryGuideTable
      split <;> rfl
    · intro q x y
      unfold texActualMovingWHighRightRows
      split <;> rfl
  · apply texActualARowObserverSpliceMaterial
    · apply texActualARowObserverSpliceMaterial
      · apply texActualARowObserverSpliceMaterial
        · apply texActualARowObserverSpliceMaterial
          · apply texActualARowObserverSpliceMaterial
            · exact texActualMovingASweepObserverMaterial _ _ _ _ _ _ _
            · exact texActualMovingASweepObserverMaterial _ _ _ _ _ _ _
          · intro q x y
            unfold texOriginalSignReserveFixedWalk
            split <;> rfl
        · intro q x y
          unfold texOriginalActualSignReadRows
          split <;> rfl
      · exact texActualMovingIncomingBranchProtectedRowsMaterial hp hd hh hr hg D E lane false low high slotLow
    · exact texActualMovingIncomingBranchProtectedRowsMaterial hp hd hh hr hg D E lane true low high slotLow

/-- The exact actual fully padded and spliced bank retains the protected A
observer at every paid or intermediate clock, not merely at terminal. -/
theorem texActualAllMovingIncomingProtectedRunMaterial {p a b k g r:Nat} (hk:0<k)
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g)
    (low high slotLow:Fin (TexActualSuccessShiftA p a)→Bool)
    (c:Configuration (texActualMovingIncomingUniformCountMaterial k*(k-1+1)) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)):
    let T:=texActualAllMovingIncomingTableMaterial hk hp hd hh hr hg D E low high slotLow
    ∀ t z,texEpochIncomingSlotProtected hp ((run T c t).tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z):=by
  intro T
  apply texActualARowObserverRunMaterial T (texEpochIncomingSlotProtected hp) _ c
  unfold T texActualAllMovingIncomingTableMaterial
  apply texActualARowObserverFixedPrefixMaterial
  intro lane
  unfold texActualMovingIncomingPaddedLaneMaterial
  apply texActualARowObserverPadTwoMaterial
  exact texActualMovingIncomingLaneProtectedRowsMaterial hp hd hh hr hg D E lane low high slotLow

end TwoTapes.Physical.Preparation
