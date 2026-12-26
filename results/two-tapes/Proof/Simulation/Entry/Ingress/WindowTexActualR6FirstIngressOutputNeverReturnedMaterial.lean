module
public import WindowTexActualR6FirstIngressSuffixMaterial
public import WindowTexActualR6EpochSentinelFirstIngressAtReachedMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The selected first ingress literal output map cannot be the
parent returned dispatcher, including either actual terminal. -/
theorem texActualR6FirstIngressOutputNeverReturnedMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial)
    {k:Nat} (width:texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k)
    (i:Fin (texActualR6FirstDirectIngressModeCountMaterial k)) :
    texActualR6FirstIngressOutputModeMaterial q W width i≠texActualR6ReturnedModeMaterial q W :=by
  have modes:=texActualR6FirstIngressOutputModesMaterial q W width
  by_cases p:i=texActualR6FirstDirectPositiveTerminalMaterial k
  · rw [p,modes.1]
    exact texActualR6CoreModesDisjointMaterial q W 18 19 (by decide) _ _
  · by_cases z:i=texActualR6FirstDirectZeroTerminalMaterial k
    · rw [z,modes.2.1]
      exact texActualR6CoreModesDisjointMaterial q W 22 19 (by decide) _ _
    · rw [modes.2.2 i p z]
      exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 14 (by decide) (Fin.cast width.symm i)).2.1

end TwoTapes.Physical.Preparation
