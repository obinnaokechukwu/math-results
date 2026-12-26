module
public import WindowTexActualR6MovingFitShiftSeamMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact paid fit/shift concatenation through any finite enclosing
mode embedding. The real measured fit and shift runs supply the
firstness obligations; actual producing retags preserve both tapes
and both heads. There is no launch/terminal tick between them. -/
theorem texActualR6MountedFitShiftPaidKernelMaterial {q Q k a b : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (shiftWidth : texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1))
    (lift : Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (S : Table Q a b) (zero : Fin Q)
    (F : Table (texActualDetectorAllFitCount k) a b)
    (L : Table (texOriginalActualAllSuccessfulShiftCount k) a b)
    (base : Configuration 90 a b) (fitPaid shiftPaid : Nat)
    (fitRows : ∀ i x y,let row:=F i x y
      S (lift (texActualR6MovingFitModeMaterial q W fitWidth i)) x y=
        ⟨lift (texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth row.state),
          row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (shiftRows : ∀ i x y,let row:=L i x y
      S (lift (texActualR6MovingShiftModeMaterial q W shiftWidth i)) x y=
        ⟨lift (texActualR6MovingShiftOutputMaterial q W shiftWidth postWidth row.state),
          row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (fitNonzero : ∀ i,lift (texActualR6MovingFitModeMaterial q W fitWidth i)≠zero)
    (shiftNonzero : ∀ i,lift (texActualR6MovingShiftModeMaterial q W shiftWidth i)≠zero)
    (fitEarly : ∀ t<fitPaid,
      (run F (texActualFixedLanePrefixSeedMaterial base (k-1)) t).state≠texActualDetectorAllFitPassStop k ∧
      (run F (texActualFixedLanePrefixSeedMaterial base (k-1)) t).state≠texActualDetectorAllFitFailStop k)
    (fitPass : (run F (texActualFixedLanePrefixSeedMaterial base (k-1)) fitPaid).state=texActualDetectorAllFitPassStop k)
    (shiftEarly :
      let d:=run F (texActualFixedLanePrefixSeedMaterial base (k-1)) fitPaid
      let tested:=phaseSpliceView (texOriginalActualFitStickyLaunch false) d
      let z:=phaseSpliceView (0:Fin 73) tested
      ∀ t<shiftPaid,(run L (texActualFixedLanePrefixSeedMaterial z (k-1)) t).state≠texOriginalActualAllSuccessfulShiftStop k)
    (shiftStop :
      let d:=run F (texActualFixedLanePrefixSeedMaterial base (k-1)) fitPaid
      let tested:=phaseSpliceView (texOriginalActualFitStickyLaunch false) d
      let z:=phaseSpliceView (0:Fin 73) tested
      (run L (texActualFixedLanePrefixSeedMaterial z (k-1)) shiftPaid).state=texOriginalActualAllSuccessfulShiftStop k) :
    let _modeF:=fun i=>lift (texActualR6MovingFitModeMaterial q W fitWidth i)
    let outF:=fun i=>lift (texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth i)
    let _modeS:=fun i=>lift (texActualR6MovingShiftModeMaterial q W shiftWidth i)
    let outS:=fun i=>lift (texActualR6MovingShiftOutputMaterial q W shiftWidth postWidth i)
    let fitSeed:=texActualFixedLanePrefixSeedMaterial base (k-1)
    let FRun:=run F fitSeed
    let d:=FRun fitPaid
    let tested:=phaseSpliceView (texOriginalActualFitStickyLaunch false) d
    let z:=phaseSpliceView (0:Fin 73) tested
    let LRun:=run L (texActualFixedLanePrefixSeedMaterial z (k-1))
    let c:=texActualMovingRetagCfgMaterial outF fitSeed
    (∀ t≤fitPaid,run S c t=texActualMovingRetagCfgMaterial outF (FRun t)) ∧
    (∀ t≤shiftPaid,run S c (fitPaid+t)=texActualMovingRetagCfgMaterial outS (LRun t)) ∧
    (∀ t<fitPaid+shiftPaid,(run S c t).state≠zero) ∧
    (run S c (fitPaid+shiftPaid)).state=lift (texActualR6MovingSuccessEntryMaterial q W postWidth) := by
  intro modeF outF modeS outS fitSeed FRun d tested z LRun c
  have exits:=texActualR6MovingFitShiftOutputModesMaterial q W fitWidth shiftWidth postWidth
  have ordinaryF : ∀ t<fitPaid,outF (FRun t).state=modeF (FRun t).state := by
    intro t ht
    exact congrArg lift (exits.2.2.1 _ (fitEarly t ht).1 (fitEarly t ht).2)
  have ordinaryS : ∀ t<shiftPaid,outS (LRun t).state=modeS (LRun t).state := by
    intro t ht
    exact congrArg lift (exits.2.2.2.2 _ (shiftEarly t ht))
  have first:=texActualMovingProducingRetagRunMaterial F S modeF outF fitSeed fitPaid fitRows ordinaryF
  have second:=texActualMovingProducingRetagRunMaterial L S modeS outS
    (texActualFixedLanePrefixSeedMaterial z (k-1)) shiftPaid shiftRows ordinaryS
  have seam0:=texActualR6MovingPassedFitShiftSeamMaterial (q:=q) W fitWidth shiftWidth postWidth d fitPass
  have seam:=congrArg (texActualMovingRetagCfgMaterial lift) seam0
  change texActualMovingRetagCfgMaterial outF d=texActualMovingRetagCfgMaterial outS
    (texActualFixedLanePrefixSeedMaterial z (k-1)) at seam
  have after : ∀ t≤shiftPaid,run S c (fitPaid+t)=texActualMovingRetagCfgMaterial outS (LRun t) := by
    intro t ht
    rw [texActualMovingRunAddMaterial,first fitPaid (Nat.le_refl _),seam]
    exact second t ht
  refine ⟨first,after,?_,?_⟩
  · intro t ht
    by_cases early:t<fitPaid
    · rw [first t (Nat.le_of_lt early)]
      change outF (FRun t).state≠zero
      rw [ordinaryF t early]
      exact fitNonzero _
    · let j:=t-fitPaid
      have pos : j<shiftPaid := by omega
      have eq : t=fitPaid+j := by omega
      rw [eq,after j (Nat.le_of_lt pos)]
      change outS (LRun j).state≠zero
      rw [ordinaryS j pos]
      exact shiftNonzero _
  · rw [after shiftPaid (Nat.le_refl _)]
    change outS (LRun shiftPaid).state=_
    exact (congrArg outS shiftStop).trans (congrArg lift exits.2.2.2.1)

/-- A failed actual detector reaches the designated physical failed
post bank on the same producing tick, with no added terminal motion. -/
theorem texActualR6MountedFitFailedPaidKernelMaterial {q Q k a b : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (shiftWidth : texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1))
    (lift : Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (S : Table Q a b) (zero : Fin Q)
    (F : Table (texActualDetectorAllFitCount k) a b)
    (base : Configuration 90 a b) (paid : Nat)
    (rows : ∀ i x y,let row:=F i x y
      S (lift (texActualR6MovingFitModeMaterial q W fitWidth i)) x y=
        ⟨lift (texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth row.state),
          row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (nonzero : ∀ i,lift (texActualR6MovingFitModeMaterial q W fitWidth i)≠zero)
    (early : ∀ t<paid,
      (run F (texActualFixedLanePrefixSeedMaterial base (k-1)) t).state≠texActualDetectorAllFitPassStop k ∧
      (run F (texActualFixedLanePrefixSeedMaterial base (k-1)) t).state≠texActualDetectorAllFitFailStop k)
    (failed : (run F (texActualFixedLanePrefixSeedMaterial base (k-1)) paid).state=texActualDetectorAllFitFailStop k) :
    let _mode:=fun i=>lift (texActualR6MovingFitModeMaterial q W fitWidth i)
    let out:=fun i=>lift (texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth i)
    let seed:=texActualFixedLanePrefixSeedMaterial base (k-1)
    let R:=run F seed
    let c:=texActualMovingRetagCfgMaterial out seed
    (∀ t≤paid,run S c t=texActualMovingRetagCfgMaterial out (R t)) ∧
    (∀ t<paid,(run S c t).state≠zero) ∧
    (run S c paid).state=lift (texActualR6MovingFailEntryMaterial q W postWidth) := by
  intro mode out seed R c
  have exits:=texActualR6MovingFitShiftOutputModesMaterial q W fitWidth shiftWidth postWidth
  have ordinary : ∀ t<paid,out (R t).state=mode (R t).state := by
    intro t ht
    exact congrArg lift (exits.2.2.1 _ (early t ht).1 (early t ht).2)
  have actual:=texActualMovingProducingRetagRunMaterial F S mode out seed paid rows ordinary
  refine ⟨actual,?_,?_⟩
  · intro t ht
    rw [actual t (Nat.le_of_lt ht)]
    change out (R t).state≠zero
    rw [ordinary t ht]
    exact nonzero _
  · rw [actual paid (Nat.le_refl _)]
    change out (R paid).state=_
    exact (congrArg out failed).trans (congrArg lift exits.2.1)

end TwoTapes.Physical.Preparation
