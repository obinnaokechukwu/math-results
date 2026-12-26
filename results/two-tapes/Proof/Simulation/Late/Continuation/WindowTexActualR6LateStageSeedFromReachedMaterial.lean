module
public import WindowTexActualR6LateRangeTwoLayoutMaterial
public import WindowTexActualR6LateNextShortStageChartMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual range2 stage0 output of next-slot short author is
the exact input of the literal 15+11k+1 stage bank. Both heads and
all raw fields are the attained configuration; no launch tick. -/
theorem texActualR6LateStageSeedFromReachedMaterial {q Q a b:Nat} (W:TexActualR6CoreWidthsMaterial)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q) (reached:Configuration Q a b)
    (atMode:reached.state=lift (texActualR6CoreModeMaterial q W 2 ⟨0,by change 0<61+11*W.lanes; omega⟩)) :
    let c:=phaseSpliceView (0:Fin 2) reached
    let stageSeed:=phaseSpliceOldCfg (11*W.lanes+1) (phaseSpliceOldCfg 5 (phaseSpliceOldCfg 8 c))
    let stageOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 2 0 (texActualR6LateStageRoomMaterial W)
      (texActualR6LateStageExitMaterial q W) i)
    texActualMovingRetagCfgMaterial stageOut stageSeed=reached := by
  intro c stageSeed stageOut
  let z:Fin (texActualR6LateStageCountMaterial W):=⟨0,by unfold texActualR6LateStageCountMaterial; omega⟩
  have stageState:stageSeed.state=z:=Fin.ext rfl
  have noExit:texActualR6LateStageExitMaterial q W z=none := by
    unfold texActualR6LateStageExitMaterial
    exact ite_eq_right (by change 0≠15+11*W.lanes; omega)
  have first:stageOut stageSeed.state=lift (texActualR6MovingRangeSubModeMaterial q W 2 0
      (texActualR6LateStageRoomMaterial W) z) := by
    rw [stageState]
    unfold stageOut texActualR6MovingRangeSubRetagMaterial
    rw [noExit]
  have mode:stageOut stageSeed.state=reached.state := first.trans
    ((congrArg lift (Fin.ext (by rfl))).trans atMode.symm)
  unfold texActualMovingRetagCfgMaterial
  change (⟨stageOut stageSeed.state,reached.tapeA,reached.tapeB,reached.headA,reached.headB⟩:Configuration Q a b)=reached
  rw [mode]

end TwoTapes.Physical.Preparation
