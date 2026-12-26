module
public import WindowTexActualR6FailedSuffixDirectMaterial
public import WindowTexOriginalFailedSuffixBoundedCountCycleMeasured
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual original range1 branch nineteen modes. The real measured
more terminal enters the fixed range4 short author0; actual last
homes reach returned. The original separate first-return lanes and
failure-only scan below the direct overlay are not modified. -/
theorem texActualR6LateBranchRoomMaterial (W:TexActualR6CoreWidthsMaterial) :
    50+(11*W.lanes+1)+19≤texActualR6CoreRangeWidthMaterial W 1 := by
  change 50+(11*W.lanes+1)+19≤70+11*W.lanes
  omega

def texActualR6LateBranchMoreModeMaterial : Fin 19 := texOriginalFailedSuffixBoundedCountDone
def texActualR6LateBranchLastModeMaterial : Fin 19 := phaseSpliceNewMode 15 (phaseSpliceNewMode 2 (1:Fin 2))

def texActualR6LateBranchExitMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial) (i:Fin 19) :
    Option (Fin (q+texActualR6CoreExtraMaterial W)) :=
  if i=texActualR6LateBranchMoreModeMaterial then some (texActualR6CoreModeMaterial q W 4 ⟨0,by change 0<10; decide⟩)
  else if i=texActualR6LateBranchLastModeMaterial then some (texActualR6ReturnedModeMaterial q W)
  else none

def texActualR6LateBranchDirectMaterial {q a b raw:Nat} (W:TexActualR6CoreWidthsMaterial)
    (F:TexSlotCounterLens b raw) (guide:Fin b→Bool) (low homeA:Fin a→Bool) (homeB:Fin raw→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b) :=
  texActualR6MovingRangeSubSuffixMaterial W 1 (50+(11*W.lanes+1)) (texActualR6LateBranchRoomMaterial W)
    (texOriginalFailedSuffixBoundedCountCycle F guide low homeA homeB) (texActualR6LateBranchExitMaterial q W) rest

theorem texActualR6LateBranchExactRowMaterial {q a b raw:Nat} (W:TexActualR6CoreWidthsMaterial)
    (F:TexSlotCounterLens b raw) (guide:Fin b→Bool) (low homeA:Fin a→Bool) (homeB:Fin raw→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i:Fin 19) (x:Fin a) (y:Fin b) :
    let loc:=texActualR6MovingRangeSubLocalMaterial W 1 (50+(11*W.lanes+1)) (texActualR6LateBranchRoomMaterial W) i
    let z:=texActualR6RangeExtraIndexMaterial W 1 loc
    let row:=texOriginalFailedSuffixBoundedCountCycle F guide low homeA homeB i x y
    texActualR6LateBranchDirectMaterial W F guide low homeA homeB rest z x y=
      ⟨texActualR6MovingRangeSubRetagMaterial q W 1 (50+(11*W.lanes+1)) (texActualR6LateBranchRoomMaterial W)
        (texActualR6LateBranchExitMaterial q W) row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro loc z row
  unfold texActualR6LateBranchDirectMaterial
  exact texActualR6MovingRangeSubSuffixExactRowMaterial W 1 (50+(11*W.lanes+1)) (texActualR6LateBranchRoomMaterial W)
    (texOriginalFailedSuffixBoundedCountCycle F guide low homeA homeB) (texActualR6LateBranchExitMaterial q W) rest i x y

theorem texActualR6LateBranchEntryMatchesFailedScanMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial) :
    texActualR6MovingRangeSubModeMaterial q W 1 (50+(11*W.lanes+1)) (texActualR6LateBranchRoomMaterial W) (0:Fin 19)=
      texActualR6FailedSuffixLateBranchModeMaterial q W := by
  apply Fin.ext
  rfl

theorem texActualR6LateBranchExitRoutesMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial) :
    texActualR6LateBranchExitMaterial q W texActualR6LateBranchMoreModeMaterial=some (texActualR6CoreModeMaterial q W 4 ⟨0,by change 0<10; decide⟩) ∧
    texActualR6LateBranchExitMaterial q W texActualR6LateBranchLastModeMaterial=some (texActualR6ReturnedModeMaterial q W) := by
  unfold texActualR6LateBranchExitMaterial
  refine ⟨ite_eq_left rfl,?_⟩
  rw [ite_eq_right (by decide : texActualR6LateBranchLastModeMaterial≠texActualR6LateBranchMoreModeMaterial),ite_eq_left rfl]

end TwoTapes.Physical.Preparation
