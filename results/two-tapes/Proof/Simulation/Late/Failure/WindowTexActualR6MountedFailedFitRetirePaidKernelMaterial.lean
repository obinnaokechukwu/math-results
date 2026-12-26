module
public import WindowTexActualR6MountedFitShiftPaidKernelMaterial
public import WindowTexActualR6MovingPostFlagRowsMaterial
public import WindowTexActualR6MovingPostFlagTablesMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual failed detector terminal already enters the failure6
local post seed. The retag changes only control; both heads and
both physical tapes are exactly the reached detector image. -/
theorem texActualR6MovingFailedFitRetireSeamMaterial {q Q k a b : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (shiftWidth : texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1))
    (lift : Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (d : Configuration (texActualDetectorAllFitCount k) a b) (failed : d.state=texActualDetectorAllFitFailStop k) :
    let tested:=phaseSpliceView (texOriginalActualFitStickyLaunch true) d
    let c:=phaseSpliceView (0:Fin 2) tested
    let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)
    texActualMovingRetagCfgMaterial (fun i=>lift (texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth i)) d=
      texActualMovingRetagCfgMaterial (fun i=>lift (texActualR6MovingPostFailedFlagOutputMaterial q W postWidth i)) seed := by
  intro tested c seed
  have seedMode : seed.state=(0:Fin 6) := rfl
  have no : (0:Fin 6)≠5 := by decide
  have target : texActualR6MovingPostFailedFlagOutputMaterial q W postWidth seed.state=
      texActualR6MovingFailEntryMaterial q W postWidth := by
    rw [seedMode]
    unfold texActualR6MovingPostFailedFlagOutputMaterial
    rw [ite_eq_right no]
    apply Fin.ext
    rfl
  have exits:=texActualR6MovingFitShiftOutputModesMaterial q W fitWidth shiftWidth postWidth
  have actual : texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth d.state=
      texActualR6MovingFailEntryMaterial q W postWidth :=
    (congrArg (texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth) failed).trans exits.2.1
  change (⟨lift (texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth d.state),d.tapeA,d.tapeB,d.headA,d.headB⟩ :
      Configuration Q a b)=
    ⟨lift (texActualR6MovingPostFailedFlagOutputMaterial q W postWidth seed.state),seed.tapeA,seed.tapeB,seed.headA,seed.headB⟩
  rw [actual,target]
  rfl

/-- No-extra-tick actual failure detector followed by real measured
saved-marker retirement and slot flag. Both local tables are
mounted in the same finite S. Their exact paid firstness receipts
prove equality at every prefix, and the final control is the real
countdown entrance (without executing its later rows). -/
theorem texActualR6MountedFailedFitRetirePaidKernelMaterial {q Q k a b : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (shiftWidth : texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1))
    (lift : Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (S : Table Q a b) (zero : Fin Q)
    (F : Table (texActualDetectorAllFitCount k) a b) (P : Table 6 a b)
    (base : Configuration 90 a b) (fitPaid postPaid : Nat)
    (fitRows : ∀ i x y,let row:=F i x y
      S (lift (texActualR6MovingFitModeMaterial q W fitWidth i)) x y=
        ⟨lift (texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth row.state),row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (postRows : ∀ i x y,let row:=P i x y
      S (lift (texActualR6MovingPostSubModeMaterial q W 49 (by omega) i)) x y=
        ⟨lift (texActualR6MovingPostFailedFlagOutputMaterial q W postWidth row.state),row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (fitNonzero : ∀ i,lift (texActualR6MovingFitModeMaterial q W fitWidth i)≠zero)
    (postNonzero : ∀ i : Fin 6,lift (texActualR6MovingPostSubModeMaterial q W 49 (by omega) i)≠zero)
    (fitEarly : ∀ t<fitPaid,
      (run F (texActualFixedLanePrefixSeedMaterial base (k-1)) t).state≠texActualDetectorAllFitPassStop k∧
      (run F (texActualFixedLanePrefixSeedMaterial base (k-1)) t).state≠texActualDetectorAllFitFailStop k)
    (fitFailed : (run F (texActualFixedLanePrefixSeedMaterial base (k-1)) fitPaid).state=texActualDetectorAllFitFailStop k)
    (postEarly :
      let d:=run F (texActualFixedLanePrefixSeedMaterial base (k-1)) fitPaid
      let tested:=phaseSpliceView (texOriginalActualFitStickyLaunch true) d
      let c:=phaseSpliceView (0:Fin 2) tested
      ∀ t<postPaid,(run P (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)) t).state≠texOriginalActualRetireSavedAndFlagStop)
    (postStop :
      let d:=run F (texActualFixedLanePrefixSeedMaterial base (k-1)) fitPaid
      let tested:=phaseSpliceView (texOriginalActualFitStickyLaunch true) d
      let c:=phaseSpliceView (0:Fin 2) tested
      (run P (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)) postPaid).state=texOriginalActualRetireSavedAndFlagStop) :
    let outF:=fun i=>lift (texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth i)
    let _modeP:=fun i : Fin 6=>lift (texActualR6MovingPostSubModeMaterial q W 49 (by omega) i)
    let outP:=fun i=>lift (texActualR6MovingPostFailedFlagOutputMaterial q W postWidth i)
    let fitSeed:=texActualFixedLanePrefixSeedMaterial base (k-1)
    let FRun:=run F fitSeed
    let d:=FRun fitPaid
    let tested:=phaseSpliceView (texOriginalActualFitStickyLaunch true) d
    let c:=phaseSpliceView (0:Fin 2) tested
    let postSeed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)
    let PRun:=run P postSeed
    let seed:=texActualMovingRetagCfgMaterial outF fitSeed
    (∀ t≤fitPaid,run S seed t=texActualMovingRetagCfgMaterial outF (FRun t)) ∧
    (∀ t≤postPaid,run S seed (fitPaid+t)=texActualMovingRetagCfgMaterial outP (PRun t)) ∧
    (∀ t<fitPaid+postPaid,(run S seed t).state≠zero) ∧
    (run S seed (fitPaid+postPaid)).state=lift (texActualR6MovingPostCountdownEntryMaterial q W postWidth) := by
  intro outF modeP outP fitSeed FRun d tested c postSeed PRun seed
  have first:=texActualR6MountedFitFailedPaidKernelMaterial W fitWidth shiftWidth postWidth lift S zero F base fitPaid
    fitRows fitNonzero fitEarly fitFailed
  have ordinary : ∀ t<postPaid,outP (PRun t).state=modeP (PRun t).state := by
    intro t ht
    have no : (PRun t).state≠5 := postEarly t ht
    change lift (texActualR6MovingPostFailedFlagOutputMaterial q W postWidth (PRun t).state)=_
    unfold texActualR6MovingPostFailedFlagOutputMaterial
    rw [ite_eq_right no]
  have second:=texActualMovingProducingRetagRunMaterial P S modeP outP postSeed postPaid postRows ordinary
  have seam : texActualMovingRetagCfgMaterial outF d=texActualMovingRetagCfgMaterial outP postSeed :=
    texActualR6MovingFailedFitRetireSeamMaterial W fitWidth shiftWidth postWidth lift d fitFailed
  have after : ∀ t≤postPaid,run S seed (fitPaid+t)=texActualMovingRetagCfgMaterial outP (PRun t) := by
    intro t ht
    rw [texActualMovingRunAddMaterial,first.1 fitPaid (Nat.le_refl _),seam]
    exact second t ht
  refine ⟨first.1,after,?_,?_⟩
  · intro t ht
    by_cases pre : t<fitPaid
    · exact first.2.1 t pre
    · let j:=t-fitPaid
      have room : j<postPaid := by omega
      have clock : t=fitPaid+j := by omega
      rw [clock,after j (Nat.le_of_lt room)]
      change outP (PRun j).state≠zero
      rw [ordinary j room]
      exact postNonzero _
  · rw [after postPaid (Nat.le_refl _)]
    change outP (PRun postPaid).state=_
    have hit : (PRun postPaid).state=5 := postStop
    rw [hit]
    change lift (texActualR6MovingPostFailedFlagOutputMaterial q W postWidth 5)=_
    unfold texActualR6MovingPostFailedFlagOutputMaterial
    rw [ite_eq_left rfl]

end TwoTapes.Physical.Preparation
