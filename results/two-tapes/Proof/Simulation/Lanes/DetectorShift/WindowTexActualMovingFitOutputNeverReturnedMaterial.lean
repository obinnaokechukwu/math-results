module
public import WindowTexActualR6MovingFitShiftModeMaterial
public import WindowTexActualR6StaticBankLayoutMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual fit output is always in ranges11,12,13 (including
its paid pass/fail producing terminals), never a parent return. -/
theorem texActualMovingFitOutputNeverReturnedMaterial (q:Nat)(W:TexActualR6CoreWidthsMaterial){k:Nat}
    (fitWidth:texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (shiftWidth:texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (postWidth:W.movingWrite=112+(k+116)*(k-1+1))(i:Fin (texActualDetectorAllFitCount k)):
    texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth i≠texActualR6ReturnedModeMaterial q W := by
  unfold texActualR6MovingFitOutputMaterial
  split
  · unfold texActualR6MovingShiftModeMaterial
    exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 12 (by decide) _).2.1
  · split
    · unfold texActualR6MovingFailEntryMaterial
      exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 13 (by decide) _).2.1
    · unfold texActualR6MovingFitModeMaterial
      exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 11 (by decide) _).2.1

end TwoTapes.Physical.Preparation
