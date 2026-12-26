module
public import WindowTexActualLateBranchNineteenAllPrefixCustodyMaterial
public import WindowTexActualR6LateBranchThroughCodeThreeMountedMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The measured mounted branch19 replay preserves the literal
local tapes, hence its actual paid prefix holds whole A and the
counter's B oldWord. The actual seed is precisely the reached
branch seed, not a synthetic new run with an assumed output. -/
theorem texActualLateBranchNineteenMountedPrefixCustodyMaterial {Q a b raw : Nat}
    (F : TexSlotCounterLens b raw) (guide : Fin b→Bool) (low homeA : Fin a→Bool) (homeB : Fin raw→Bool)
    (S : Table Q a b) (mode : Fin 19→Fin Q) (localSeed : Configuration 19 a b)
    (reached : Configuration Q a b) (paid : Nat)
    (seam : reached=texActualMovingRetagCfgMaterial mode localSeed)
    (replay : ∀ t≤paid,run S reached t=texActualMovingRetagCfgMaterial mode
      (run (texOriginalFailedSuffixBoundedCountCycle F guide low homeA homeB) localSeed t)) :
    ∀ t≤paid,(run S reached t).tapeA=reached.tapeA ∧
      ∀ z,F.oldWord ((run S reached t).tapeB z)=F.oldWord (reached.tapeB z) := by
  intro t ht
  have localHeld:=texActualLateBranchNineteenAllPrefixCustodyMaterial F guide low homeA homeB localSeed t
  have seedA : reached.tapeA=localSeed.tapeA := congrArg Configuration.tapeA seam
  have seedB : reached.tapeB=localSeed.tapeB := congrArg Configuration.tapeB seam
  rw [replay t ht,seedA,seedB]
  exact localHeld

end TwoTapes.Physical.Preparation
