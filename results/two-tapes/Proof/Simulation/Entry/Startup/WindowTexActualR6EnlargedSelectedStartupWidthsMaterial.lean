module
public import WindowTexActualR6SelectedStartupLocalMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Distinct physical reservation count and logical lane count.
The actual expanded raw startup has its physical block count
in the real finite mode width and stop. Every logical lane
bank keeps its genuine independently fixed k. -/
def texActualR6EnlargedSelectedStartupWidthsMaterial
    (blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress : Nat) :
    TexActualR6CoreWidthsMaterial :=
  ⟨blocks,K,k,movingCopy,movingFit,movingShift,movingWrite,
    texActualSelectedFullStartupRawModeCount blocks K,allLanes,ingress⟩

def texActualR6EnlargedSelectedStartupStopMaterial (blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress : Nat) :
    Fin (texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress).startupModes :=
  texActualSelectedFullStartupRawStop blocks K

theorem texActualR6EnlargedSelectedStartupWidthsFieldsMaterial
    (blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress : Nat) :
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    W.blocks=blocks ∧ W.slotFactor=K ∧ W.lanes=k ∧ W.startupModes=texActualSelectedFullStartupRawModeCount blocks K ∧
    W.epochAllLaneModes=allLanes ∧ W.firstDirectIngressModes=ingress :=by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end TwoTapes.Physical.Preparation
