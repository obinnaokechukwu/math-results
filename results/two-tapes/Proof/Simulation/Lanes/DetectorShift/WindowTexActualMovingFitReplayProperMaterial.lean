module
public import WindowTexActualMovingFitOutputNeverReturnedMaterial
public import WindowTexActualR6MovingFitShiftSeamMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texActualMovingFitReplayProperMaterial {q Q a b k:Nat}(W:TexActualR6CoreWidthsMaterial)
    (fitWidth:texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (shiftWidth:texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (postWidth:W.movingWrite=112+(k+116)*(k-1+1))
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)(inj:Function.Injective lift)
    (S:Table Q a b)(F:Table (texActualDetectorAllFitCount k) a b)
    (x:Configuration Q a b)(seed:Configuration (texActualDetectorAllFitCount k) a b)(paid:Nat)
    (replay:∀ t≤paid,run S x t=texActualMovingRetagCfgMaterial (fun i=>lift (texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth i)) (run F seed t)):
    ∀ t≤paid,(run S x t).state≠lift (texActualR6ReturnedModeMaterial q W) := by
  intro t ht
  rw [replay t ht]
  intro eq
  exact texActualMovingFitOutputNeverReturnedMaterial q W fitWidth shiftWidth postWidth (run F seed t).state (inj eq)

end TwoTapes.Physical.Preparation
