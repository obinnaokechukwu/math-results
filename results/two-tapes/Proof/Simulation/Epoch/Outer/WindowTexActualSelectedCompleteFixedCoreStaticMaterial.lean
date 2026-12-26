module
public import WindowTexActualSelectedCompleteFixedCoreChoiceMaterial
public import WindowTexActualR6RootUnitReturnStaticRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The exact literal allocator terminal index of the chosen
enlarged complete core, keeping physical blocks k+10 separate
from its k logical lanes. -/
def texActualSelectedCompleteFixedAllocatorStopChoiceMaterial (k K : Nat):
    Fin (texActualSelectedEnlargedCompleteControllerWidthsMaterial k K).startupModes:=
  texActualR6EnlargedSelectedStartupStopMaterial (k+10) K k
    (texOriginalActualMovingFullReturnCount K k+20) (texActualDetectorAllFitCount k)
    (texOriginalActualAllSuccessfulShiftCount k) (112+(k+116)*(k-1+1))
    (k*(315+2*k)+10) (texActualR6FirstDirectIngressModeCountMaterial k)

/-- All seven literal singleton-mode separations and the
actual returned-unit B-left physical row for the once-selected
complete enlarged static core. No dependence on a root receipt
or future execution. -/
theorem texActualSelectedCompleteFixedCoreStaticMaterial {k g : Nat}
    (X : TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g)
    (kPos : 0<k) (K : Nat):
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let core:=texActualSelectedCompleteFixedCoreChoiceMaterial X kPos K
    let returned:=texActualR6ReturnedModeMaterial 0 W
    let peek:=texActualR6PeekModeMaterial 0 W
    let zero:=texActualR6ZeroModeMaterial 0 W
    let producer:=texActualR6CoreModeMaterial 0 W 0
      (texActualR6StartupSentinelProducerLocalMaterial W (texActualSelectedCompleteFixedAllocatorStopChoiceMaterial k K))
    let live:=texActualR6CoreModeMaterial 0 W 0 (texActualR6StartupSentinelHomeLocalMaterial W 0)
    peek≠producer ∧ peek≠live ∧ zero≠returned ∧ returned≠peek ∧ peek≠zero ∧ returned≠producer ∧ returned≠live ∧
    ∀ x y,core returned x y=⟨peek,x,y,.stay,.left⟩ :=by
  intro W core returned peek zero producer live
  unfold core texActualSelectedCompleteFixedCoreChoiceMaterial texActualSelectedEnlargedCompleteCueCoreMaterial
  apply texActualR6RootUnitReturnStaticRowsMaterial

end TwoTapes.Physical.Preparation
