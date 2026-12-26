module
public import WindowTexActualR6EpochSentinelCallerMaterial
public import WindowTexActualR6LateBranchThroughCodeThreeMountedMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Before an actual mounted physical subbank's measured first exit,
its literal local state remains in the chosen physical range. The
actual outer epoch+sentinel retag is injective, so it cannot be the
parent returned dispatcher. This is a control-mode consequence of
actual replay and actual local firstness, not global future avoidance. -/
theorem texActualR6MountedPhysicalProperReturnAvoidanceMaterial {q n a b : Nat}
    (W : TexActualR6CoreWidthsMaterial) (opening closing : Nat) (bank : Fin 23)
    (physical : bank.val<18) (off : Nat) (room : off+n≤texActualR6CoreRangeWidthMaterial W bank.val)
    (exit : Fin n→Option (Fin (q+texActualR6CoreExtraMaterial W)))
    (T : Table n a b)
    (S : Table (q+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial opening closing+1) a b)
    (localSeed : Configuration n a b)
    (reached : Configuration (q+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial opening closing+1) a b)
    (paid : Nat) :
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let mode:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W bank off room exit i)
    (∀ t≤paid,run S reached t=texActualMovingRetagCfgMaterial mode (run T localSeed t)) →
    (∀ t<paid,exit (run T localSeed t).state=none) →
    ∀ t<paid,(run S reached t).state≠lift (texActualR6ReturnedModeMaterial q W) := by
  intro lift mode replay early t ht bad
  have atMode := congrArg Configuration.state (replay t ht.le)
  rw [atMode] at bad
  change lift (texActualR6MovingRangeSubRetagMaterial q W bank off room exit (run T localSeed t).state)=
    lift (texActualR6ReturnedModeMaterial q W) at bad
  have coreEq := (texActualEpochSentinelOldModeInjectiveMaterial opening closing) bad
  unfold texActualR6MovingRangeSubRetagMaterial at coreEq
  rw [early t ht] at coreEq
  exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W bank physical
    (texActualR6MovingRangeSubLocalMaterial W bank off room (run T localSeed t).state)).2.1 coreEq

/-- The actual last/more branch19 has precisely the two producing
local terminal modes. Neither occurs before the measured cut;
its actual same fixed S prefix thus cannot be an early parent return. -/
theorem texActualR6LateBranchNineteenProperReturnAvoidanceMaterial {q a b raw : Nat}
    (W : TexActualR6CoreWidthsMaterial) (opening closing : Nat)
    (F : TexSlotCounterLens b raw) (guide : Fin b→Bool) (low homeA : Fin a→Bool) (homeB : Fin raw→Bool)
    (S : Table (q+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial opening closing+1) a b)
    (localSeed : Configuration 19 a b)
    (reached : Configuration (q+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial opening closing+1) a b)
    (paid : Nat) :
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let T:=texOriginalFailedSuffixBoundedCountCycle F guide low homeA homeB
    let mode:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 1 (50+(11*W.lanes+1))
      (texActualR6LateBranchRoomMaterial W) (texActualR6LateBranchExitMaterial q W) i)
    (∀ t≤paid,run S reached t=texActualMovingRetagCfgMaterial mode (run T localSeed t)) →
    (∀ t<paid,(run T localSeed t).state≠texActualR6LateBranchMoreModeMaterial ∧
      (run T localSeed t).state≠texActualR6LateBranchLastModeMaterial) →
    ∀ t<paid,(run S reached t).state≠lift (texActualR6ReturnedModeMaterial q W) := by
  intro lift T mode replay early
  apply texActualR6MountedPhysicalProperReturnAvoidanceMaterial W opening closing 1 (by decide)
    (50+(11*W.lanes+1)) (texActualR6LateBranchRoomMaterial W) (texActualR6LateBranchExitMaterial q W)
    T S localSeed reached paid replay
  intro t ht
  unfold texActualR6LateBranchExitMaterial
  rw [ite_eq_right (early t ht).1,ite_eq_right (early t ht).2]

end TwoTapes.Physical.Preparation
