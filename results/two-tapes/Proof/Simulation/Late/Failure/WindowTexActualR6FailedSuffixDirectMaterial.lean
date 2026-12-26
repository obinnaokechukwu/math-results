module
public import WindowTexActualR6MovingRangeSubMaterial
public import WindowTexActualFailedSuffixClearRewindMaterial
public import WindowTexOriginalFailedSuffixBoundedFlagCountCyclicTable
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original late direct range1: offsets reset15, choose3,
positive17, zero15, writer11n+1, then branch19. The failure-only
scan stops at the true current stalled slot then enters branch0.
The layout uses physical W.lanes, not the runtime stopped index. -/
def texActualR6FailedSuffixLateBranchModeMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial) : Fin (q+texActualR6CoreExtraMaterial W) :=
  texActualR6CoreModeMaterial q W 1 ⟨50+(11*W.lanes+1),by
    change 50+(11*W.lanes+1)<70+11*W.lanes
    omega⟩

theorem texActualR6FailedClearRoomMaterial (W:TexActualR6CoreWidthsMaterial) : 0+4≤texActualR6CoreRangeWidthMaterial W 7 := by change 0+4≤4+21; decide
theorem texActualR6FailedScanRoomMaterial (W:TexActualR6CoreWidthsMaterial) : 4+21≤texActualR6CoreRangeWidthMaterial W 7 := by
  change 4+21≤4+21
  exact le_rfl

def texActualR6FailedScanModeMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial) (i:Fin 21) : Fin (q+texActualR6CoreExtraMaterial W) :=
  texActualR6MovingRangeSubModeMaterial q W 7 4 (texActualR6FailedScanRoomMaterial W) i

def texActualR6FailedClearExitMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial) (i:Fin 4) :
    Option (Fin (q+texActualR6CoreExtraMaterial W)) :=
  if i=phaseSpliceNewMode 2 (1:Fin 2) then some (texActualR6FailedScanModeMaterial q W 0) else none

def texActualR6FailedScanExitMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial) (i:Fin 21) :
    Option (Fin (q+texActualR6CoreExtraMaterial W)) :=
  if i=1 then some (texActualR6FailedSuffixLateBranchModeMaterial q W) else none

/-- Exactly original 4+21 mode physical range7. The newly measured
clear and rewind is the actual chosen clear bank; the original
bounded scan reads its physical A flag and actual counter. No
extra terminal tick at either seam. -/
def texActualR6FailedSuffixDirectMaterial {q a b raw:Nat} (W:TexActualR6CoreWidthsMaterial)
    (F:TexSlotCounterLens b raw) (guide:Fin b→Bool) (low homeA stop:Fin a→Bool) (homeB:Fin raw→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b) :=
  let scan:=texOriginalFailedSuffixBoundedFlagCountTable F guide low homeA stop homeB
  let scanDirect:=texActualR6MovingRangeSubSuffixMaterial W 7 4 (texActualR6FailedScanRoomMaterial W) scan
    (texActualR6FailedScanExitMaterial q W) rest
  texActualR6MovingRangeSubSuffixMaterial W 7 0 (texActualR6FailedClearRoomMaterial W) (texActualFailedSuffixClearRewindTableMaterial F)
    (texActualR6FailedClearExitMaterial q W) scanDirect

theorem texActualR6FailedSuffixClearExactRowMaterial {q a b raw:Nat} (W:TexActualR6CoreWidthsMaterial)
    (F:TexSlotCounterLens b raw) (guide:Fin b→Bool) (low homeA stop:Fin a→Bool) (homeB:Fin raw→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i:Fin 4) (x:Fin a) (y:Fin b) :
    let loc:=texActualR6MovingRangeSubLocalMaterial W 7 0 (texActualR6FailedClearRoomMaterial W) i
    let z:=texActualR6RangeExtraIndexMaterial W 7 loc
    let row:=texActualFailedSuffixClearRewindTableMaterial F i x y
    texActualR6FailedSuffixDirectMaterial W F guide low homeA stop homeB rest z x y=
      ⟨texActualR6MovingRangeSubRetagMaterial q W 7 0 (texActualR6FailedClearRoomMaterial W)
        (texActualR6FailedClearExitMaterial q W) row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro loc z row
  unfold texActualR6FailedSuffixDirectMaterial
  exact texActualR6MovingRangeSubSuffixExactRowMaterial W 7 0 (texActualR6FailedClearRoomMaterial W)
    (texActualFailedSuffixClearRewindTableMaterial F) (texActualR6FailedClearExitMaterial q W) _ i x y

theorem texActualR6FailedSuffixScanExactRowMaterial {q a b raw:Nat} (W:TexActualR6CoreWidthsMaterial)
    (F:TexSlotCounterLens b raw) (guide:Fin b→Bool) (low homeA stop:Fin a→Bool) (homeB:Fin raw→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i:Fin 21) (x:Fin a) (y:Fin b) :
    let loc:=texActualR6MovingRangeSubLocalMaterial W 7 4 (texActualR6FailedScanRoomMaterial W) i
    let z:=texActualR6RangeExtraIndexMaterial W 7 loc
    let row:=texOriginalFailedSuffixBoundedFlagCountTable F guide low homeA stop homeB i x y
    texActualR6FailedSuffixDirectMaterial W F guide low homeA stop homeB rest z x y=
      ⟨texActualR6MovingRangeSubRetagMaterial q W 7 4 (texActualR6FailedScanRoomMaterial W)
        (texActualR6FailedScanExitMaterial q W) row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro loc z row
  unfold texActualR6FailedSuffixDirectMaterial
  have above:texActualR6CoreOffsetMaterial W 7+0+4≤z.val := by
    change texActualR6CoreOffsetMaterial W 7+0+4≤texActualR6CoreOffsetMaterial W 7+(4+i.val)
    omega
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 7 0 (texActualR6FailedClearRoomMaterial W)
      (texActualFailedSuffixClearRewindTableMaterial F) (texActualR6FailedClearExitMaterial q W) _ z x y (Or.inr above)]
  exact texActualR6MovingRangeSubSuffixExactRowMaterial W 7 4 (texActualR6FailedScanRoomMaterial W)
    (texOriginalFailedSuffixBoundedFlagCountTable F guide low homeA stop homeB) (texActualR6FailedScanExitMaterial q W) rest i x y

theorem texActualR6FailedSuffixDirectOutsideMaterial {q a b raw:Nat} (W:TexActualR6CoreWidthsMaterial)
    (F:TexSlotCounterLens b raw) (guide:Fin b→Bool) (low homeA stop:Fin a→Bool) (homeB:Fin raw→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (z:Fin (texActualR6CoreExtraMaterial W)) (x:Fin a) (y:Fin b)
    (outside:z.val<texActualR6CoreOffsetMaterial W 7 ∨ texActualR6CoreOffsetMaterial W 7+25≤z.val) :
    texActualR6FailedSuffixDirectMaterial W F guide low homeA stop homeB rest z x y=rest z x y := by
  unfold texActualR6FailedSuffixDirectMaterial
  have out1:z.val<texActualR6CoreOffsetMaterial W 7+0 ∨ texActualR6CoreOffsetMaterial W 7+0+4≤z.val := by rcases outside with h|h <;> omega
  have out2:z.val<texActualR6CoreOffsetMaterial W 7+4 ∨ texActualR6CoreOffsetMaterial W 7+4+21≤z.val := by rcases outside with h|h <;> omega
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 7 0 (texActualR6FailedClearRoomMaterial W)
      (texActualFailedSuffixClearRewindTableMaterial F) (texActualR6FailedClearExitMaterial q W) _ z x y out1]
  exact texActualR6MovingRangeSubSuffixOutsideMaterial W 7 4 (texActualR6FailedScanRoomMaterial W)
    (texOriginalFailedSuffixBoundedFlagCountTable F guide low homeA stop homeB) (texActualR6FailedScanExitMaterial q W) rest z x y out2

end TwoTapes.Physical.Preparation
