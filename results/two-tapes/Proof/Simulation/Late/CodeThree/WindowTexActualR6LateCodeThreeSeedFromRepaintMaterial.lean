module
public import WindowTexActualR6LateCodeThreeRangeOneDirectMaterial
public import WindowTexActualR6MovingFitShiftSeamMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual range3 repaint producing reset0 is exactly the
selected code3 prepare15 physical seed. All fields/head positions
are the actually attained ones, no extra launch tick. -/
theorem texActualR6LateCodeThreeSeedFromRepaintMaterial {q Q a b:Nat} (W:TexActualR6CoreWidthsMaterial)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q) (reached:Configuration Q a b)
    (atMode:reached.state=lift (texActualR6LateReturnResetModeMaterial q W)) :
    let c:=phaseSpliceView (0:Fin 2) reached
    let localSeed:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 c))
    let out:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 1 0
      (texActualR6LateCodeThreePrepareRoomMaterial W) (texActualR6LateCodeThreePrepareExitMaterial q W) i)
    texActualMovingRetagCfgMaterial out localSeed=reached := by
  intro c localSeed out
  have mode:out localSeed.state=reached.state := by
    rw [atMode]
    change out 0=_
    unfold out texActualR6MovingRangeSubRetagMaterial texActualR6LateCodeThreePrepareExitMaterial
    rw [ite_eq_right (by decide:(0:Fin 15)≠14),texActualR6LateCodeThreeInitialSeamMaterial]
  unfold texActualMovingRetagCfgMaterial
  change (⟨out localSeed.state,reached.tapeA,reached.tapeB,reached.headA,reached.headB⟩:Configuration Q a b)=reached
  rw [mode]

end TwoTapes.Physical.Preparation
