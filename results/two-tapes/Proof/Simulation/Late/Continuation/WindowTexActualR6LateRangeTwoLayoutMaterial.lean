module
public import WindowTexActualR6MovingRangeSubMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original range2 four literal widths and producing terminals.
The fixed W.lanes are the physical selected lane cardinality; no
logical-lane equality or actual execution is claimed here. -/
def texActualR6LateStageCountMaterial (W:TexActualR6CoreWidthsMaterial) : Nat := 15+(11*W.lanes+1)

theorem texActualR6LateStageRoomMaterial (W:TexActualR6CoreWidthsMaterial) :
    0+texActualR6LateStageCountMaterial W≤texActualR6CoreRangeWidthMaterial W 2 := by
  change 0+(15+(11*W.lanes+1))≤61+11*W.lanes
  omega

theorem texActualR6LateChoiceRoomMaterial (W:TexActualR6CoreWidthsMaterial) :
    texActualR6LateStageCountMaterial W+3≤texActualR6CoreRangeWidthMaterial W 2 := by
  change 15+(11*W.lanes+1)+3≤61+11*W.lanes
  omega

theorem texActualR6LatePositiveRoomMaterial (W:TexActualR6CoreWidthsMaterial) :
    (texActualR6LateStageCountMaterial W+3)+32≤texActualR6CoreRangeWidthMaterial W 2 := by
  change 15+(11*W.lanes+1)+3+32≤61+11*W.lanes
  omega

theorem texActualR6LateZeroRoomMaterial (W:TexActualR6CoreWidthsMaterial) :
    (texActualR6LateStageCountMaterial W+3+32)+10≤texActualR6CoreRangeWidthMaterial W 2 := by
  change 15+(11*W.lanes+1)+3+32+10≤61+11*W.lanes
  omega

def texActualR6LateStageExitMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial)
    (i:Fin (texActualR6LateStageCountMaterial W)) : Option (Fin (q+texActualR6CoreExtraMaterial W)) :=
  if i.val=15+11*W.lanes then
    some (texActualR6MovingRangeSubModeMaterial q W 2 (texActualR6LateStageCountMaterial W) (texActualR6LateChoiceRoomMaterial W) (0:Fin 3))
  else none

def texActualR6LateChoiceExitMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial)
    (i:Fin 3) : Option (Fin (q+texActualR6CoreExtraMaterial W)) :=
  if i=1 then some (texActualR6MovingRangeSubModeMaterial q W 2 (texActualR6LateStageCountMaterial W+3+32)
    (texActualR6LateZeroRoomMaterial W) (0:Fin 10))
  else if i=2 then some (texActualR6MovingRangeSubModeMaterial q W 2 (texActualR6LateStageCountMaterial W+3)
    (texActualR6LatePositiveRoomMaterial W) (0:Fin 32))
  else none

def texActualR6LatePositiveExitMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial)
    (i:Fin 32) : Option (Fin (q+texActualR6CoreExtraMaterial W)) :=
  if i=31 then some (texActualR6PreparedModeMaterial q W) else none

def texActualR6LateZeroExitMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial)
    (i:Fin 10) : Option (Fin (q+texActualR6CoreExtraMaterial W)) :=
  if i=9 then some (texActualR6ZeroModeMaterial q W) else none

structure TexActualR6LateRangeTwoBanksMaterial (W:TexActualR6CoreWidthsMaterial) (a b:Nat) where
  stages : Table (texActualR6LateStageCountMaterial W) a b
  choose : Table 3 a b
  positive : Table 32 a b
  zero : Table 10 a b

def texActualR6LateRangeTwoDirectMaterial {q a b:Nat} (W:TexActualR6CoreWidthsMaterial)
    (C:TexActualR6LateRangeTwoBanksMaterial W a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b) :=
  let z := texActualR6MovingRangeSubSuffixMaterial W 2 (texActualR6LateStageCountMaterial W+3+32)
    (texActualR6LateZeroRoomMaterial W) C.zero (texActualR6LateZeroExitMaterial q W) rest
  let p := texActualR6MovingRangeSubSuffixMaterial W 2 (texActualR6LateStageCountMaterial W+3)
    (texActualR6LatePositiveRoomMaterial W) C.positive (texActualR6LatePositiveExitMaterial q W) z
  let c := texActualR6MovingRangeSubSuffixMaterial W 2 (texActualR6LateStageCountMaterial W)
    (texActualR6LateChoiceRoomMaterial W) C.choose (texActualR6LateChoiceExitMaterial q W) p
  texActualR6MovingRangeSubSuffixMaterial W 2 0 (texActualR6LateStageRoomMaterial W) C.stages (texActualR6LateStageExitMaterial q W) c

end TwoTapes.Physical.Preparation
