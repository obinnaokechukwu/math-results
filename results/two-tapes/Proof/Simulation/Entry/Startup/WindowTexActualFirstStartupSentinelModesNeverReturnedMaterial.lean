module
public import WindowTexActualR6StartupSentinelAddressesMaterial
public import WindowTexActualR6EpochSentinelCallerMaterial
public import WindowTexActualR6MountedPhysicalProperReturnAvoidanceMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal actual first-startup modes (prepared dispatch, original
range-zero producer/scan and new seen sentinel) are all distinct
from the parent returned address. The sentinel's newly appended
seen state is not an old epoch mode. -/
theorem texActualFirstStartupSentinelModesNeverReturnedMaterial
    (q opening closing:Nat) (W:TexActualR6CoreWidthsMaterial) (allocatorStop:Fin W.startupModes) :
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let ret:=lift (texActualR6ReturnedModeMaterial q W)
    let producer:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    lift (texActualR6PreparedModeMaterial q W)≠ret ∧
    (∀i:Fin (texActualR6CoreRangeWidthMaterial W 0),lift (texActualR6CoreModeMaterial q W 0 i)≠ret) ∧
    ∀i:Fin 4,texActualProducerSentinelMode producer live done i≠ret :=by
  intro lift ret producer live done
  have inj:=texActualEpochSentinelOldModeInjectiveMaterial (q:=q+texActualR6CoreExtraMaterial W) opening closing
  have core (i:Fin (texActualR6CoreRangeWidthMaterial W 0)):lift (texActualR6CoreModeMaterial q W 0 i)≠ret:=by
    intro eq
    exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 0 (by decide) i).2.1 (inj eq)
  refine ⟨?_,core,?_⟩
  · intro eq
    exact texActualR6CoreModesDisjointMaterial q W 18 19 (by decide) _ _ (inj eq)
  · intro i
    unfold texActualProducerSentinelMode
    split
    · exact core (texActualR6StartupSentinelProducerLocalMaterial W allocatorStop)
    · split
      · exact core (texActualR6StartupSentinelHomeLocalMaterial W 0)
      · split
        · exact texActualProducerSentinelLastApart _
        · exact core (texActualR6StartupSentinelHomeLocalMaterial W 1)

/-- Route through the exact literal subrange retag. Every native
local replay prefix avoids parent return if each *actual* producing
exit is a nonreturning core address; this includes its paid terminal
without confusing the old local state with the retagged target. -/
theorem texActualR6MountedPhysicalAllPrefixNonreturnMaterial
    {q n a b:Nat} (W:TexActualR6CoreWidthsMaterial) (opening closing:Nat)
    (bank:Fin 23) (physical:bank.val<18) (off:Nat) (room:off+n≤texActualR6CoreRangeWidthMaterial W bank.val)
    (exit:Fin n→Option (Fin (q+texActualR6CoreExtraMaterial W)))
    (T:Table n a b)
    (S:Table (q+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial opening closing+1) a b)
    (localSeed:Configuration n a b)
    (reached:Configuration (q+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial opening closing+1) a b)
    (paid:Nat)
    (exits:∀i j,exit i=some j → j≠texActualR6ReturnedModeMaterial q W) :
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let mode:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W bank off room exit i)
    (∀ t≤paid,run S reached t=texActualMovingRetagCfgMaterial mode (run T localSeed t)) →
    ∀t≤paid,(run S reached t).state≠lift (texActualR6ReturnedModeMaterial q W) :=by
  intro lift mode replay t ht bad
  have atMode:=congrArg Configuration.state (replay t ht)
  rw [atMode] at bad
  change lift (texActualR6MovingRangeSubRetagMaterial q W bank off room exit (run T localSeed t).state)=
    lift (texActualR6ReturnedModeMaterial q W) at bad
  have coreEq:=(texActualEpochSentinelOldModeInjectiveMaterial opening closing) bad
  unfold texActualR6MovingRangeSubRetagMaterial at coreEq
  cases h:exit (run T localSeed t).state with
  | none =>
    rw [h] at coreEq
    exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W bank physical
      (texActualR6MovingRangeSubLocalMaterial W bank off room (run T localSeed t).state)).2.1 coreEq
  | some j =>
    rw [h] at coreEq
    exact exits _ _ h coreEq

end TwoTapes.Physical.Preparation
