module
public import WindowTexActualMovingReturnBRowObserverMaterial
public import WindowTexOriginalActualMovingFixedReturnLaneTables
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualMovingReturnSeekObserverMaterial {a b : Nat} {V : Type}
    (side : SeekSide) (dir : CopyDirection) (stopA : Fin a → Bool) (stopB : Fin b → Bool)
    (obs : Fin b → V) : TexActualBRowObserverMaterial (taggedSeekTable side dir stopA stopB) obs := by
  intro q x y
  unfold taggedSeekTable
  split
  · split <;> rfl
  · rfl

theorem texActualMovingReturnRulerObserverMaterial {a b : Nat} {V : Type}
    (mark : Fin a → Bool) (ma mb : Motion) (last : Bool) (obs : Fin b → V) :
    TexActualBRowObserverMaterial (signedRulerDriveTable mark ma mb last) obs := by
  intro q x y
  unfold signedRulerDriveTable
  split
  · split <;> rfl
  · rfl

theorem texActualMovingReturnSweepObserverMaterial {a b : Nat} {V : Type}
    (low high : Fin a → Bool) (b₁ b₂ : Motion) (last₁ last₂ : Bool) (obs : Fin b → V) :
    TexActualBRowObserverMaterial (signedRulerSweepPair low high b₁ b₂ last₁ last₂) obs := by
  unfold signedRulerSweepPair
  apply texActualBRowObserverSpliceMaterial
  · exact texActualMovingReturnRulerObserverMaterial high .right b₁ last₁ obs
  · exact texActualMovingReturnRulerObserverMaterial low .left b₂ last₂ obs

/-- Each actual signed return row changes only the intended
logical B word or its independent guide. The physical mirror,
packed record control and allocator/Bp observers never change
while either actual signed return branch traverses W. -/
theorem texActualMovingReturnBranchMirrorRowsMaterial {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (reverse : Bool)
    (slotLow : Fin (TexActualSuccessShiftA p a) → Bool) :
    let obs := fun w:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)=>
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) w)
    TexActualBRowObserverMaterial (texOriginalActualOrientedReturnBranchTable hp hd hh hr hg D E lane reverse slotLow) obs := by
  intro obs
  unfold texOriginalActualOrientedReturnBranchTable
  apply texActualBRowObserverSpliceMaterial
  · apply texActualBRowObserverSpliceMaterial
    · apply texActualBRowObserverSpliceMaterial
      · exact texActualMovingReturnSeekObserverMaterial _ _ _ _ obs
      · intro q x y
        unfold texOriginalActualShiftRetainedCueRows
        split
        · exact congrArg (texEpochMirrorRawControl hp hd hh hr) (texEpochLaneGuidePutFields D hg y lane.castSucc false).2.2.2
        · rfl
    · intro q x y
      unfold texEpochInitialWindowDepositSignedTable
      split
      · exact (texEpochInitialWindowDepositWordFields hp hd hh hr E lane hg y _).2.1
      · rfl
  · apply texActualBRowObserverSpliceMaterial
    · exact texActualMovingReturnRulerObserverMaterial slotLow .left .stay false obs
    · intro q x y
      unfold texOriginalActualRetainedEdgeRewindTable
      split <;> rfl

theorem texActualMovingReturnLaneMirrorRowsMaterial {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (low high slotLow : Fin (TexActualSuccessShiftA p a) → Bool) :
    let obs := fun w:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)=>
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) w)
    TexActualBRowObserverMaterial (texOriginalActualMovingReturnLaneTable hp hd hh hr hg D E lane low high slotLow) obs := by
  intro obs
  unfold texOriginalActualMovingReturnLaneTable
  apply texActualBRowObserverSpliceMaterial
  · apply texActualBRowObserverSpliceMaterial
    · apply texActualBRowObserverSpliceMaterial
      · apply texActualBRowObserverSpliceMaterial
        · apply texActualBRowObserverSpliceMaterial
          · exact texActualMovingReturnSweepObserverMaterial low high .right .stay true false obs
          · exact texActualMovingReturnSweepObserverMaterial low high .right .stay true false obs
        · intro q x y
          unfold texOriginalSignReserveFixedWalk
          split <;> rfl
      · intro q x y
        unfold texOriginalActualSignReadRows
        split <;> rfl
    · exact texActualMovingReturnBranchMirrorRowsMaterial hp hd hh hr hg D E lane false slotLow
  · exact texActualMovingReturnBranchMirrorRowsMaterial hp hd hh hr hg D E lane true slotLow

theorem texActualAllMovingReturnMirrorRunMaterial {p a b k g r : Nat} (hk : 0<k)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (low high slotLow : Fin (TexActualSuccessShiftA p a) → Bool)
    (c : Configuration (texOriginalMovingReturnUniformCount k*(k-1+1)) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) :
    let T:=texOriginalActualAllMovingReturnTable hk hp hd hh hr hg D E low high slotLow
    ∀ t z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) ((run T c t).tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) := by
  intro T
  let obs := fun w:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)=>
    texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) w)
  apply texActualBRowObserverRunMaterial T obs _ c
  unfold T texOriginalActualAllMovingReturnTable
  apply texActualBRowObserverFixedPrefixMaterial
  intro l
  unfold texOriginalActualMovingReturnPaddedLane
  apply texActualBRowObserverPadTwoMaterial
  exact texActualMovingReturnLaneMirrorRowsMaterial hp hd hh hr hg D E l low high slotLow

end TwoTapes.Physical.Preparation
