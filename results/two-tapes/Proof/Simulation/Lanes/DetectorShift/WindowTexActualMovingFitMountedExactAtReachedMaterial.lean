module
public import WindowTexActualR6MountedFitShiftPaidKernelMaterial
public import WindowTexActualR6CueOnlyAllLaneRetagModeAndPoseMaterial
public import WindowTexActualFixedOldQuietPhysicalPrefixMaterial
public import WindowTexActualR6MovingFitShiftSeamMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

theorem texActualMovingFitSeedAtReachedMaterial {q Q k a b:Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (fitWidth:texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (shiftWidth:texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (postWidth:W.movingWrite=112+(k+116)*(k-1+1))
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q) (x:Configuration Q a b):
    let initial:Fin (texActualDetectorAllFitCount k):=⟨0,Nat.mul_pos (by decide:0<90) (Nat.succ_pos (k-1))⟩
    let base:=phaseSpliceView (0:Fin 90) x
    let seed:=texActualFixedLanePrefixSeedMaterial base (k-1)
    let outF:=fun i=>lift (texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth i)
    x.state=lift (texActualR6MovingFitModeMaterial q W fitWidth initial) →
    texActualMovingRetagCfgMaterial outF seed=x:=by
  intro initial base seed outF hit
  have fields:=texActualMovingLaneSeedFieldsMaterial base (k-1)
  have seedVal:seed.state.val=0:=fields.1
  have seedMode:seed.state=initial:=Fin.ext seedVal
  have pass:seed.state≠texActualDetectorAllFitPassStop k:=by
    intro eq
    have v:=congrArg Fin.val eq
    rw [seedVal] at v
    change 0=90*(k-1)+89 at v
    omega
  have fail:seed.state≠texActualDetectorAllFitFailStop k:=by
    intro eq
    have v:=congrArg Fin.val eq
    rw [seedVal] at v
    change 0=90*(k-1)+88 at v
    omega
  have exits:=texActualR6MovingFitShiftOutputModesMaterial q W fitWidth shiftWidth postWidth
  have st:outF seed.state=x.state:=(congrArg lift (exits.2.2.1 _ pass fail)).trans
    ((congrArg (fun i=>lift (texActualR6MovingFitModeMaterial q W fitWidth i)) seedMode).trans hit.symm)
  exact texActualRetagCfgOfFieldsMaterial outF seed x st fields.2.1 fields.2.2.1 fields.2.2.2.1 fields.2.2.2.2

/-- Actual attained detector mode and measured local cut yield exact
all-prefix fixed P Work, and true fail/shift producing route. Both
terminals are preserved on their actual same measured physical clock. -/
theorem texActualMovingFitMountedExactAtReachedMaterial {q Q k a b u v g:Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (fitWidth:texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (shiftWidth:texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (postWidth:W.movingWrite=112+(k+116)*(k-1+1))
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q) (S:Table Q a b) (zero returned:Fin Q)
    (F:Table (texActualDetectorAllFitCount k) a b)
    (x:Configuration Q a b) (paid:Nat) (failed:Bool)
    (launch:Fin u) (high:Fin a→Bool)
    (unit:OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (fixed:Fin v) (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) (ownsA ownsB:Int→Prop):
    let initial:Fin (texActualDetectorAllFitCount k):=⟨0,Nat.mul_pos (by decide:0<90) (Nat.succ_pos (k-1))⟩
    let base:=phaseSpliceView (0:Fin 90) x
    let seed:=texActualFixedLanePrefixSeedMaterial base (k-1)
    let modeF:=fun i=>lift (texActualR6MovingFitModeMaterial q W fitWidth i)
    let outF:=fun i=>lift (texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth i)
    let R:=run F seed
    let y:=R paid
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let wrap (z:Configuration Q a b):=texActualNonrootPhysicalWrap (u:=u) z fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    x.state=modeF initial →
    (∀ i x y,let row:=F i x y;S (modeF i) x y=⟨outF row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) →
    (∀ i,modeF i≠zero) →
    (∀ t<paid,(R t).state≠texActualDetectorAllFitPassStop k∧(R t).state≠texActualDetectorAllFitFailStop k) →
    y.state=(if failed then texActualDetectorAllFitFailStop k else texActualDetectorAllFitPassStop k) →
    (∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB) →
    (∀ t≤paid,run S x t=texActualMovingRetagCfgMaterial outF (R t)) ∧
    (run S x paid).state=(if failed then lift (texActualR6MovingFailEntryMaterial q W postWidth)
      else lift (texActualR6MovingShiftModeMaterial q W shiftWidth (texActualR6MovingShiftLaunchMaterial k))) ∧
    (∀ t≤paid,Work t (wrap x)=some (wrap (run S x t),texTwoTapeOriginalQuietReports (run S x) cursor ordinal 0 t)) ∧
    (∀ t≤paid,ownsA (run S x t).headA∧ownsB (run S x t).headB) :=by
  intro initial base seed modeF outF R y P wrap Work mode rows nonzero early hit visits
  have eq:=texActualMovingFitSeedAtReachedMaterial W fitWidth shiftWidth postWidth lift x mode
  have exits:=texActualR6MovingFitShiftOutputModesMaterial q W fitWidth shiftWidth postWidth
  have ordinary (t:Nat)(ht:t<paid):outF (R t).state=modeF (R t).state:=
    congrArg lift (exits.2.2.1 _ (early t ht).1 (early t ht).2)
  have replay (t:Nat)(ht:t≤paid):run S x t=texActualMovingRetagCfgMaterial outF (R t):=by
    have physical:=texActualMovingProducingRetagRunMaterial F S modeF outF seed paid rows ordinary t ht
    rw [eq] at physical
    exact physical
  have away (t:Nat)(ht:t<paid):(run S x t).state≠zero:=by
    rw [replay t (Nat.le_of_lt ht)]
    change outF (R t).state≠zero
    rw [ordinary t ht]
    exact nonzero _
  refine ⟨replay,?_,texActualFixedOldQuietPhysicalPrefixMaterial S zero returned launch high unit fixed x source coins ordinal coin cursor paid latch away,?_⟩
  · rw [replay paid le_rfl]
    change outF y.state=_
    rw [hit]
    cases failed
    · exact congrArg lift exits.1
    · exact congrArg lift exits.2.1
  · intro t ht
    rw [replay t ht]
    exact visits t ht

end TwoTapes.Physical.Preparation
