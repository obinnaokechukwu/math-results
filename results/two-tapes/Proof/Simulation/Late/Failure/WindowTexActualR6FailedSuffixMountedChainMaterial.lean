module
public import WindowTexActualR6FailedSuffixDirectMaterial
public import WindowTexActualR6MountedMovingRangeSubBankMaterial
public import WindowTexActualR6MovingPostPieceChainMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual selected fixed range7 execution. The scan seed is the
actual reached clear/rewind physical output, not an independent
configuration. Both genuine producing terminals retag in-place,
preserving every physical visit and the literal paid clock. -/
theorem texActualR6FailedSuffixMountedChainMaterial {q Q a b raw:Nat} (W:TexActualR6CoreWidthsMaterial)
    (F:TexSlotCounterLens b raw) (guide:Fin b→Bool) (low homeA stop:Fin a→Bool) (homeB:Fin raw→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q) (S:Table Q a b) (zero:Fin Q)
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
    (clearVisits:∀ t≤clearPaid,
      ownsA (run (texActualFailedSuffixClearRewindTableMaterial F) (phaseSpliceOldCfg 2 c) t).headA ∧
      ownsB (run (texActualFailedSuffixClearRewindTableMaterial F) (phaseSpliceOldCfg 2 c) t).headB)
    (scanEarly:let x:=phaseSpliceView (0:Fin 21) (run (texActualFailedSuffixClearRewindTableMaterial F) (phaseSpliceOldCfg 2 c) clearPaid)
      ∀ t<scanPaid,(run (texOriginalFailedSuffixBoundedFlagCountTable F guide low homeA stop homeB) x t).state≠1)
    (scanHit:let x:=phaseSpliceView (0:Fin 21) (run (texActualFailedSuffixClearRewindTableMaterial F) (phaseSpliceOldCfg 2 c) clearPaid)
      (run (texOriginalFailedSuffixBoundedFlagCountTable F guide low homeA stop homeB) x scanPaid).state=1)
    (scanVisits:let x:=phaseSpliceView (0:Fin 21) (run (texActualFailedSuffixClearRewindTableMaterial F) (phaseSpliceOldCfg 2 c) clearPaid)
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
    let finish:=texActualMovingRetagCfgMaterial scanOut (run scan scanLocal scanPaid)
    let paid:=clearPaid+scanPaid
    run S seed paid=finish ∧
    (∀ t<paid,(run S seed t).state≠zero) ∧
    (∀ t≤paid,ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB) ∧
    finish.state=lift (texActualR6FailedSuffixLateBranchModeMaterial q W) := by
  intro clear clearLocal clearOut seed scan scanLocal scanOut finish paid
  let direct:=texActualR6FailedSuffixDirectMaterial W F guide low homeA stop homeB rest
  have clearNone (t:Nat) (ht:t<clearPaid):texActualR6FailedClearExitMaterial q W (run clear clearLocal t).state=none :=
    ite_eq_right (clearEarly t ht)
  obtain ⟨creplay,cquiet⟩:=texActualR6MountedMovingRangeSubBankMaterial W 7 0 (texActualR6FailedClearRoomMaterial W)
    clear (texActualR6FailedClearExitMaterial q W) direct lift S zero nonzero covered
    (texActualR6FailedSuffixClearExactRowMaterial W F guide low homeA stop homeB rest)
    clearLocal clearPaid clearNone
  have sNone (t:Nat) (ht:t<scanPaid):texActualR6FailedScanExitMaterial q W (run scan scanLocal t).state=none :=
    ite_eq_right (scanEarly t ht)
  obtain ⟨sreplay,squiet⟩:=texActualR6MountedMovingRangeSubBankMaterial W 7 4 (texActualR6FailedScanRoomMaterial W)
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
  have atStop:run S seed paid=finish := by
    change run S seed (clearPaid+scanPaid)=_
    rw [texActualMovingRunAddMaterial,seam]
    exact sreplay scanPaid le_rfl
  refine ⟨atStop,?_,?_,?_⟩
  · intro t ht
    by_cases before:t<clearPaid
    · exact cquiet t before
    · have add:clearPaid+(t-clearPaid)=t:=by omega
      have later:t-clearPaid<scanPaid:=by dsimp [paid] at ht; omega
      rw [←add,texActualMovingRunAddMaterial,seam]
      exact squiet _ later
  · intro t ht
    by_cases before:t≤clearPaid
    · rw [creplay t before]
      exact clearVisits t before
    · have add:clearPaid+(t-clearPaid)=t:=by omega
      have later:t-clearPaid≤scanPaid:=by dsimp [paid] at ht; omega
      have replay:run S nextSeed (t-clearPaid)=texActualMovingRetagCfgMaterial scanOut (run scan scanLocal (t-clearPaid)):=sreplay _ later
      rw [←add,texActualMovingRunAddMaterial,seam,replay]
      exact scanVisits _ later
  · change scanOut (run scan scanLocal scanPaid).state=_
    rw [scanHit]
    rfl

end TwoTapes.Physical.Preparation
