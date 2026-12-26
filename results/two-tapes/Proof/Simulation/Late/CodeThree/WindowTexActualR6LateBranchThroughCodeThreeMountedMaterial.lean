module
public import WindowTexActualR6FailedLateContinuationDirectMaterial
public import WindowTexActualR6LateCodeThreeRangeOneRowsMaterial
public import WindowTexActualR6MountedMovingRangeSubBankMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Mounted real late branch19 on one chosen combined direct
continuation. Last and more are actual physical producing rows;
the return/short destination is fixed before execution. -/
theorem texActualR6LateBranchThroughCodeThreeMountedMaterial {q Q p a b ar:Nat} (W:TexActualR6CoreWidthsMaterial)
    (hk:0<W.lanes) (C:TexActualLateCodeThreeBanksMaterial W.lanes (TexActualSuccessShiftA p a) b)
    (hw:0<UnitRulerB (ConsumedPackedB a)) (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA:0<TexActualDetectorDeepRawA a) (hp:0<p)
    (F:TexSlotCounterLens b ar) (loB hiB guide:Fin b→Bool)
    (low homeA stop:Fin (TexActualSuccessShiftA p a)→Bool) (homeB:Fin ar→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin b→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) b)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q) (S:Table Q (TexActualSuccessShiftA p a) b) (zero:Fin Q)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 1),lift (texActualR6CoreModeMaterial q W 1 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 1)) x y,
      let cm:=texActualR6CoreModeMaterial q W 1 loc
      let z:=texActualR6RangeExtraIndexMaterial W 1 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (c:Configuration 19 (TexActualSuccessShiftA p a) b) (paid:Nat)
    (early:∀ t<paid,(run (texOriginalFailedSuffixBoundedCountCycle F guide low homeA homeB) c t).state≠texActualR6LateBranchMoreModeMaterial ∧
      (run (texOriginalFailedSuffixBoundedCountCycle F guide low homeA homeB) c t).state≠texActualR6LateBranchLastModeMaterial) :
    let L:=texOriginalFailedSuffixBoundedCountCycle F guide low homeA homeB
    let out:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 1 (50+(11*W.lanes+1)) (texActualR6LateBranchRoomMaterial W)
      (texActualR6LateBranchExitMaterial q W) i)
    let seed:=texActualMovingRetagCfgMaterial out c
    (∀ t≤paid,run S seed t=texActualMovingRetagCfgMaterial out (run L c t)) ∧
    (∀ t<paid,(run S seed t).state≠zero) := by
  intro L out seed
  have noExit (t:Nat) (ht:t<paid):texActualR6LateBranchExitMaterial q W (run L c t).state=none := by
    unfold texActualR6LateBranchExitMaterial
    rw [ite_eq_right (early t ht).1,ite_eq_right (early t ht).2]
  have exactRow (i:Fin 19) (x:Fin (TexActualSuccessShiftA p a)) (y:Fin b) :
      let loc:=texActualR6MovingRangeSubLocalMaterial W 1 (50+(11*W.lanes+1)) (texActualR6LateBranchRoomMaterial W) i
      let z:=texActualR6RangeExtraIndexMaterial W 1 loc
      let row:=L i x y
      texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) z x y=
        ⟨texActualR6MovingRangeSubRetagMaterial q W 1 (50+(11*W.lanes+1)) (texActualR6LateBranchRoomMaterial W)
          (texActualR6LateBranchExitMaterial q W) row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    intro loc z row
    have val:z.val=texActualR6CoreOffsetMaterial W 1+(50+(11*W.lanes+1)+i.val):=rfl
    have outside:texActualR6CoreOffsetMaterial W 1+50+(11*W.lanes+1)≤z.val := by
      rw [val]
      omega
    rw [texActualR6LateCodeThreeOutsideMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) z x y (Or.inr outside)]
    exact texActualR6FailedLateContinuationBranchRowMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest i x y
  exact texActualR6MountedMovingRangeSubBankMaterial W 1 (50+(11*W.lanes+1)) (texActualR6LateBranchRoomMaterial W)
    L (texActualR6LateBranchExitMaterial q W) (texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest))
    lift S zero nonzero covered exactRow c paid noExit

end TwoTapes.Physical.Preparation
