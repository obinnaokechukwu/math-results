module
public import WindowTexActualLateBranchNineteenAllPrefixCustodyMaterial
public import WindowTexActualFailedSuffixClearRewindMaterial
public import WindowTexOriginalFailedSuffixBoundedFlagCountCyclicTable
import Lean.Elab.Tactic.Omega
public import WindowTexActualR6FailedSuffixMountedChainMaterial
public import WindowTexActualMovingRetagObserverReplayMaterial
public import WindowTexActualR6MountedMovingRangeSubBankMaterial
public import WindowTexActualR6MovingPostPieceChainMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original failed suffix clear/rewind: every literal row echoes
A and preserves the whole independently observed B old word. -/
theorem texActualFailedClearRowCustodyMaterial {a b raw:Nat}(F:TexSlotCounterLens b raw):
    ∀ q (x:Fin a) y,(texActualFailedSuffixClearRewindTableMaterial F q x y).writeA=x ∧
      F.oldWord (texActualFailedSuffixClearRewindTableMaterial F q x y).writeB=F.oldWord y := by
  have clear:∀ q (x:Fin a) y,id (texOriginalFailedSuffixCounterClearOutTable F q x y).writeA=id x∧
      F.oldWord (texOriginalFailedSuffixCounterClearOutTable F q x y).writeB=F.oldWord y:= by
    intro q x y
    unfold texOriginalFailedSuffixCounterClearOutTable
    split
    · exact ⟨rfl,F.oldPut _ _⟩
    · exact ⟨rfl,rfl⟩
  have rewind:∀ q (x:Fin a) y,id (texOriginalWritebackParkedBLeftTable F.lo q x y).writeA=id x∧
      F.oldWord (texOriginalWritebackParkedBLeftTable F.lo q x y).writeB=F.oldWord y:= by
    intro q x y
    unfold texOriginalWritebackParkedBLeftTable
    split <;> exact ⟨rfl,rfl⟩
  unfold texActualFailedSuffixClearRewindTableMaterial
  exact texActualLateBranchSpliceWriteCustodyMaterial _ _ _ _ id F.oldWord clear rewind

/-- The 21-state cyclic failed scan contains the same genuine
19-state measured cycle, with two echo selector states. -/
theorem texActualFailedScanCyclicRowCustodyMaterial {a b raw:Nat}
    (F:TexSlotCounterLens b raw)(guide:Fin b→Bool)(low homeA stop:Fin a→Bool)(homeB:Fin raw→Bool):
    ∀ q x y,(texOriginalFailedSuffixBoundedFlagCountTable F guide low homeA stop homeB q x y).writeA=x∧
      F.oldWord (texOriginalFailedSuffixBoundedFlagCountTable F guide low homeA stop homeB q x y).writeB=F.oldWord y := by
  intro q x y
  unfold texOriginalFailedSuffixBoundedFlagCountTable
  split
  · split <;> exact ⟨rfl,rfl⟩
  · exact texActualLateBranchNineteenRowCustodyMaterial F guide low homeA homeB _ x y

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual selected fixed range7 execution. The scan seed is the
actual reached clear/rewind physical output, not an independent
configuration. Both genuine producing terminals retag in-place,
preserving every physical visit and the literal paid clock. -/
theorem texActualR6FailedSuffixMountedChainCustodyMaterial {q Q a b raw:Nat} (W:TexActualR6CoreWidthsMaterial)
    (F:TexSlotCounterLens b raw) (guide:Fin b→Bool) (low homeA stop:Fin a→Bool) (homeB:Fin raw→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q) (inj:Function.Injective lift) (S:Table Q a b) (zero:Fin Q)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 7),lift (texActualR6CoreModeMaterial q W 7 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 7)) x y,
      let cm:=texActualR6CoreModeMaterial q W 7 loc
      let z:=texActualR6RangeExtraIndexMaterial W 7 loc
      let row:=texActualR6FailedSuffixDirectMaterial W F guide low homeA stop homeB rest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (c:Configuration 2 a b) (clearPaid scanPaid:Nat)
    (clearEarly:∀ t<clearPaid,
      (run (texActualFailedSuffixClearRewindTableMaterial F) (phaseSpliceOldCfg 2 c) t).state≠phaseSpliceNewMode 2 (1:Fin 2))
    (clearHit:(run (texActualFailedSuffixClearRewindTableMaterial F) (phaseSpliceOldCfg 2 c) clearPaid).state=phaseSpliceNewMode 2 (1:Fin 2))
    (ownsA ownsB:Int→Prop)
    (_clearVisits:∀ t≤clearPaid,
      ownsA (run (texActualFailedSuffixClearRewindTableMaterial F) (phaseSpliceOldCfg 2 c) t).headA ∧
      ownsB (run (texActualFailedSuffixClearRewindTableMaterial F) (phaseSpliceOldCfg 2 c) t).headB)
    (scanEarly:let x:=phaseSpliceView (0:Fin 21) (run (texActualFailedSuffixClearRewindTableMaterial F) (phaseSpliceOldCfg 2 c) clearPaid)
      ∀ t<scanPaid,(run (texOriginalFailedSuffixBoundedFlagCountTable F guide low homeA stop homeB) x t).state≠1)
    (_scanHit:let x:=phaseSpliceView (0:Fin 21) (run (texActualFailedSuffixClearRewindTableMaterial F) (phaseSpliceOldCfg 2 c) clearPaid)
      (run (texOriginalFailedSuffixBoundedFlagCountTable F guide low homeA stop homeB) x scanPaid).state=1)
    (_scanVisits:let x:=phaseSpliceView (0:Fin 21) (run (texActualFailedSuffixClearRewindTableMaterial F) (phaseSpliceOldCfg 2 c) clearPaid)
      ∀ t≤scanPaid,ownsA (run (texOriginalFailedSuffixBoundedFlagCountTable F guide low homeA stop homeB) x t).headA ∧
        ownsB (run (texOriginalFailedSuffixBoundedFlagCountTable F guide low homeA stop homeB) x t).headB) :
    let clear:=texActualFailedSuffixClearRewindTableMaterial (a:=a) F
    let clearLocal:=phaseSpliceOldCfg 2 c
    let clearOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 7 0 (texActualR6FailedClearRoomMaterial W)
      (texActualR6FailedClearExitMaterial q W) i)
    let seed:=texActualMovingRetagCfgMaterial clearOut clearLocal
    let scan:=texOriginalFailedSuffixBoundedFlagCountTable F guide low homeA stop homeB
    let scanLocal:=phaseSpliceView (0:Fin 21) (run clear clearLocal clearPaid)
    let scanOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 7 4 (texActualR6FailedScanRoomMaterial W)
      (texActualR6FailedScanExitMaterial q W) i)
    let _finish:=texActualMovingRetagCfgMaterial scanOut (run scan scanLocal scanPaid)
    let paid:=clearPaid+scanPaid
    ∀ t≤paid,(run S seed t).state≠lift (texActualR6ReturnedModeMaterial q W) ∧
      (run S seed t).tapeA=seed.tapeA ∧
      ∀ z,F.oldWord ((run S seed t).tapeB z)=F.oldWord (seed.tapeB z) := by
  intro clear clearLocal clearOut seed scan scanLocal scanOut finish paid
  let direct:=texActualR6FailedSuffixDirectMaterial W F guide low homeA stop homeB rest
  have clearNone (t:Nat) (ht:t<clearPaid):texActualR6FailedClearExitMaterial q W (run clear clearLocal t).state=none :=
    ite_eq_right (clearEarly t ht)
  obtain ⟨creplay,_cquiet⟩:=texActualR6MountedMovingRangeSubBankMaterial W 7 0 (texActualR6FailedClearRoomMaterial W)
    clear (texActualR6FailedClearExitMaterial q W) direct lift S zero nonzero covered
    (texActualR6FailedSuffixClearExactRowMaterial W F guide low homeA stop homeB rest)
    clearLocal clearPaid clearNone
  have sNone (t:Nat) (ht:t<scanPaid):texActualR6FailedScanExitMaterial q W (run scan scanLocal t).state=none :=
    ite_eq_right (scanEarly t ht)
  obtain ⟨sreplay,_squiet⟩:=texActualR6MountedMovingRangeSubBankMaterial W 7 4 (texActualR6FailedScanRoomMaterial W)
    scan (texActualR6FailedScanExitMaterial q W) direct lift S zero nonzero covered
    (texActualR6FailedSuffixScanExactRowMaterial W F guide low homeA stop homeB rest)
    scanLocal scanPaid sNone
  let nextSeed:=texActualMovingRetagCfgMaterial scanOut scanLocal
  have seam:run S seed clearPaid=nextSeed := by
    rw [creplay clearPaid le_rfl]
    have st:clearOut (run clear clearLocal clearPaid).state=scanOut 0 := by
      rw [clearHit]
      rfl
    change (⟨clearOut (run clear clearLocal clearPaid).state,(run clear clearLocal clearPaid).tapeA,
      (run clear clearLocal clearPaid).tapeB,(run clear clearLocal clearPaid).headA,(run clear clearLocal clearPaid).headB⟩:Configuration Q a b)=nextSeed
    rw [st]
    rfl
  have clearProper(i:Fin 4):clearOut i≠lift (texActualR6ReturnedModeMaterial q W):=by
    intro eq
    have core:=inj eq
    change texActualR6MovingRangeSubRetagMaterial q W 7 0 (texActualR6FailedClearRoomMaterial W) (texActualR6FailedClearExitMaterial q W) i=_
      at core
    unfold texActualR6MovingRangeSubRetagMaterial at core
    by_cases hit:i=phaseSpliceNewMode 2 (1:Fin 2)
    · rw [texActualR6FailedClearExitMaterial,ite_eq_left hit] at core
      change texActualR6FailedScanModeMaterial q W 0=texActualR6ReturnedModeMaterial q W at core
      unfold texActualR6FailedScanModeMaterial texActualR6MovingRangeSubModeMaterial at core
      exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 7 (by decide) _).2.1 core
    · rw [texActualR6FailedClearExitMaterial,ite_eq_right hit] at core
      change texActualR6MovingRangeSubModeMaterial q W 7 0 (texActualR6FailedClearRoomMaterial W) i=texActualR6ReturnedModeMaterial q W at core
      unfold texActualR6MovingRangeSubModeMaterial at core
      exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 7 (by decide) _).2.1 core
  have scanProper(i:Fin 21):scanOut i≠lift (texActualR6ReturnedModeMaterial q W):=by
    intro eq
    have core:=inj eq
    change texActualR6MovingRangeSubRetagMaterial q W 7 4 (texActualR6FailedScanRoomMaterial W) (texActualR6FailedScanExitMaterial q W) i=_
      at core
    unfold texActualR6MovingRangeSubRetagMaterial at core
    by_cases hit:i=1
    · rw [texActualR6FailedScanExitMaterial,ite_eq_left hit] at core
      change texActualR6FailedSuffixLateBranchModeMaterial q W=texActualR6ReturnedModeMaterial q W at core
      unfold texActualR6FailedSuffixLateBranchModeMaterial at core
      exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 1 (by decide) _).2.1 core
    · rw [texActualR6FailedScanExitMaterial,ite_eq_right hit] at core
      change texActualR6MovingRangeSubModeMaterial q W 7 4 (texActualR6FailedScanRoomMaterial W) i=texActualR6ReturnedModeMaterial q W at core
      unfold texActualR6MovingRangeSubModeMaterial at core
      exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 7 (by decide) _).2.1 core
  have clearA:TexActualARowObserverMaterial clear id:=fun q x y=>(texActualFailedClearRowCustodyMaterial F q x y).1
  have clearB:TexActualBRowObserverMaterial clear F.oldWord:=fun q x y=>(texActualFailedClearRowCustodyMaterial F q x y).2
  have scanA:TexActualARowObserverMaterial scan id:=fun q x y=>(texActualFailedScanCyclicRowCustodyMaterial F guide low homeA stop homeB q x y).1
  have scanB:TexActualBRowObserverMaterial scan F.oldWord:=fun q x y=>(texActualFailedScanCyclicRowCustodyMaterial F guide low homeA stop homeB q x y).2
  have ar:=texActualMovingRetagAObserverReplayMaterial clear S id clearA clearLocal seed clearOut clearPaid rfl creplay
  have br:=texActualMovingRetagBObserverReplayMaterial clear S F.oldWord clearB clearLocal seed clearOut clearPaid rfl creplay
  have an:=texActualMovingRetagAObserverReplayMaterial scan S id scanA scanLocal nextSeed scanOut scanPaid rfl sreplay
  have bn:=texActualMovingRetagBObserverReplayMaterial scan S F.oldWord scanB scanLocal nextSeed scanOut scanPaid rfl sreplay
  intro t ht
  by_cases before:t≤clearPaid
  · refine ⟨?_,funext (ar t before),br t before⟩
    rw [creplay t before]
    exact clearProper (run clear clearLocal t).state
  · have add:clearPaid+(t-clearPaid)=t:=by omega
    have later:t-clearPaid≤scanPaid:=by dsimp [paid] at ht; omega
    have midA:(∀ z,nextSeed.tapeA z=seed.tapeA z):=by rw [←seam]; exact ar clearPaid le_rfl
    have midB:∀ z,F.oldWord (nextSeed.tapeB z)=F.oldWord (seed.tapeB z):=by rw [←seam]; exact br clearPaid le_rfl
    rw [←add,texActualMovingRunAddMaterial,seam]
    refine ⟨?_,funext (fun z=>(an _ later z).trans (midA z)),fun z=>(bn _ later z).trans (midB z)⟩
    rw [sreplay _ later]
    exact scanProper (run scan scanLocal (t-clearPaid)).state

end TwoTapes.Physical.Preparation
