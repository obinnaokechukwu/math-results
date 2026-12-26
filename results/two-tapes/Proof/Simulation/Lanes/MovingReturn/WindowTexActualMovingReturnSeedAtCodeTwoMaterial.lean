module
public import WindowTexActualR6MovingReturnSuffixRowsMaterial
public import WindowTexActualR6CueOnlyAllLaneRetagModeAndPoseMaterial
public import WindowTexActualR6MovingReturnChainMaterial
public import WindowTexActualR6EpochSentinelMovingReturnQuietWorkMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The native code2 dispatched moving return state is exactly the
literal local-body zero retag, preserving all physical words and poses.
No new tick is inserted before the measured readback. -/
theorem texActualMovingReturnSeedAtCodeTwoMaterial {q a b K k opening closing:Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (width:W.movingCopy=texOriginalActualMovingFullReturnCount K k+20)
    (x:Configuration (q+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial opening closing+1) a b):
    let _count:=texOriginalActualMovingFullReturnCount K k
    let room:=texActualR6MovingReturnBodyRoomMaterial W width
    let exit:=texActualR6MovingReturnExitMaterial q W width
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let output:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 10 0 room exit i)
    let base:=phaseSpliceView (0:Fin 3) x
    let seedRead:=phaseSpliceOldCfg 5 (phaseSpliceOldCfg 16 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg (K+11) base)))
    let seed:=phaseSpliceOldCfg (texOriginalMovingReturnUniformCount k*(k-1+1)) (phaseSpliceOldCfg 6 seedRead)
    x.state=lift (texActualR6CoreModeMaterial q W 10 ⟨0,by change 0<W.movingCopy; rw [width]; omega⟩) →
    texActualMovingRetagCfgMaterial output seed=x :=by
  intro _count room exit lift output base seedRead seed mode
  have zero:seed.state.val=0:=rfl
  have value:exit seed.state=none:=by
    have pos:seed.state≠texOriginalActualMovingFullReturnPositiveStop K k:=by
      intro same
      have h:=congrArg Fin.val same
      rw [zero] at h
      dsimp [texOriginalActualMovingFullReturnPositiveStop,phaseSpliceNewMode] at h
      omega
    have neg:seed.state≠texOriginalActualMovingFullReturnNegativeStop K k:=by
      intro same
      have h:=congrArg Fin.val same
      rw [zero] at h
      dsimp [texOriginalActualMovingFullReturnNegativeStop,phaseSpliceNewMode] at h
      omega
    unfold exit texActualR6MovingReturnExitMaterial
    rw [ite_eq_right (fun h=>h.elim pos neg)]
  have st:output seed.state=x.state:=by
    unfold output texActualR6MovingRangeSubRetagMaterial
    rw [value,mode]
    apply congrArg lift
    unfold texActualR6MovingRangeSubModeMaterial
    apply congrArg (texActualR6CoreModeMaterial q W 10)
    apply Fin.ext
    exact zero
  exact texActualRetagCfgOfFieldsMaterial output seed x st rfl rfl rfl rfl

end TwoTapes.Physical.Preparation
