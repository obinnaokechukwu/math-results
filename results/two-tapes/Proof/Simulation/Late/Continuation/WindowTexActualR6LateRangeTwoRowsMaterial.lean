module
public import WindowTexActualR6LateRangeTwoLayoutMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Exact original late selected physical rows, no local output
assumption. Earlier disjoint subrange overlays fall through to
their actual current bank using only fixed static offsets. -/
theorem texActualR6LateStageExactRowMaterial {q a b:Nat} (W:TexActualR6CoreWidthsMaterial)
    (C:TexActualR6LateRangeTwoBanksMaterial W a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i:Fin (texActualR6LateStageCountMaterial W)) (x:Fin a) (y:Fin b) :
    let z:=texActualR6RangeExtraIndexMaterial W 2 (texActualR6MovingRangeSubLocalMaterial W 2 0 (texActualR6LateStageRoomMaterial W) i)
    let row:=C.stages i x y
    texActualR6LateRangeTwoDirectMaterial W C rest z x y=
      ⟨texActualR6MovingRangeSubRetagMaterial q W 2 0 (texActualR6LateStageRoomMaterial W) (texActualR6LateStageExitMaterial q W) row.state,
        row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro z row
  unfold texActualR6LateRangeTwoDirectMaterial
  exact texActualR6MovingRangeSubSuffixExactRowMaterial W 2 0 (texActualR6LateStageRoomMaterial W) C.stages
    (texActualR6LateStageExitMaterial q W) _ i x y

theorem texActualR6LateChoiceExactRowMaterial {q a b:Nat} (W:TexActualR6CoreWidthsMaterial)
    (C:TexActualR6LateRangeTwoBanksMaterial W a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i:Fin (3)) (x:Fin a) (y:Fin b) :
    let z:=texActualR6RangeExtraIndexMaterial W 2 (texActualR6MovingRangeSubLocalMaterial W 2 (texActualR6LateStageCountMaterial W) (texActualR6LateChoiceRoomMaterial W) i)
    let row:=C.choose i x y
    texActualR6LateRangeTwoDirectMaterial W C rest z x y=
      ⟨texActualR6MovingRangeSubRetagMaterial q W 2 (texActualR6LateStageCountMaterial W) (texActualR6LateChoiceRoomMaterial W) (texActualR6LateChoiceExitMaterial q W) row.state,
        row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro z row
  have zv : z.val=texActualR6CoreOffsetMaterial W 2+(texActualR6LateStageCountMaterial W+i.val) := rfl
  have outStage : texActualR6CoreOffsetMaterial W 2+0+texActualR6LateStageCountMaterial W≤z.val := by
    rw [zv]
    omega
  unfold texActualR6LateRangeTwoDirectMaterial
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 2 0 (texActualR6LateStageRoomMaterial W) C.stages
    (texActualR6LateStageExitMaterial q W) _ z x y (Or.inr outStage)]
  exact texActualR6MovingRangeSubSuffixExactRowMaterial W 2 (texActualR6LateStageCountMaterial W) (texActualR6LateChoiceRoomMaterial W) C.choose
    (texActualR6LateChoiceExitMaterial q W) _ i x y

theorem texActualR6LatePositiveExactRowMaterial {q a b:Nat} (W:TexActualR6CoreWidthsMaterial)
    (C:TexActualR6LateRangeTwoBanksMaterial W a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i:Fin (32)) (x:Fin a) (y:Fin b) :
    let z:=texActualR6RangeExtraIndexMaterial W 2 (texActualR6MovingRangeSubLocalMaterial W 2 (texActualR6LateStageCountMaterial W+3) (texActualR6LatePositiveRoomMaterial W) i)
    let row:=C.positive i x y
    texActualR6LateRangeTwoDirectMaterial W C rest z x y=
      ⟨texActualR6MovingRangeSubRetagMaterial q W 2 (texActualR6LateStageCountMaterial W+3) (texActualR6LatePositiveRoomMaterial W) (texActualR6LatePositiveExitMaterial q W) row.state,
        row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro z row
  have zv : z.val=texActualR6CoreOffsetMaterial W 2+((texActualR6LateStageCountMaterial W+3)+i.val) := rfl
  have outStage : texActualR6CoreOffsetMaterial W 2+0+texActualR6LateStageCountMaterial W≤z.val := by
    rw [zv]
    omega
  have outChoice : texActualR6CoreOffsetMaterial W 2+(texActualR6LateStageCountMaterial W)+3≤z.val := by
    rw [zv]
    omega
  unfold texActualR6LateRangeTwoDirectMaterial
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 2 0 (texActualR6LateStageRoomMaterial W) C.stages
    (texActualR6LateStageExitMaterial q W) _ z x y (Or.inr outStage)]
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 2 (texActualR6LateStageCountMaterial W) (texActualR6LateChoiceRoomMaterial W) C.choose
    (texActualR6LateChoiceExitMaterial q W) _ z x y (Or.inr outChoice)]
  exact texActualR6MovingRangeSubSuffixExactRowMaterial W 2 (texActualR6LateStageCountMaterial W+3) (texActualR6LatePositiveRoomMaterial W) C.positive
    (texActualR6LatePositiveExitMaterial q W) _ i x y

theorem texActualR6LateZeroExactRowMaterial {q a b:Nat} (W:TexActualR6CoreWidthsMaterial)
    (C:TexActualR6LateRangeTwoBanksMaterial W a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i:Fin (10)) (x:Fin a) (y:Fin b) :
    let z:=texActualR6RangeExtraIndexMaterial W 2 (texActualR6MovingRangeSubLocalMaterial W 2 (texActualR6LateStageCountMaterial W+3+32) (texActualR6LateZeroRoomMaterial W) i)
    let row:=C.zero i x y
    texActualR6LateRangeTwoDirectMaterial W C rest z x y=
      ⟨texActualR6MovingRangeSubRetagMaterial q W 2 (texActualR6LateStageCountMaterial W+3+32) (texActualR6LateZeroRoomMaterial W) (texActualR6LateZeroExitMaterial q W) row.state,
        row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro z row
  have zv : z.val=texActualR6CoreOffsetMaterial W 2+((texActualR6LateStageCountMaterial W+3+32)+i.val) := rfl
  have outStage : texActualR6CoreOffsetMaterial W 2+0+texActualR6LateStageCountMaterial W≤z.val := by
    rw [zv]
    omega
  have outChoice : texActualR6CoreOffsetMaterial W 2+(texActualR6LateStageCountMaterial W)+3≤z.val := by
    rw [zv]
    omega
  have outPositive : texActualR6CoreOffsetMaterial W 2+(texActualR6LateStageCountMaterial W+3)+32≤z.val := by
    rw [zv]
    omega
  unfold texActualR6LateRangeTwoDirectMaterial
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 2 0 (texActualR6LateStageRoomMaterial W) C.stages
    (texActualR6LateStageExitMaterial q W) _ z x y (Or.inr outStage)]
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 2 (texActualR6LateStageCountMaterial W) (texActualR6LateChoiceRoomMaterial W) C.choose
    (texActualR6LateChoiceExitMaterial q W) _ z x y (Or.inr outChoice)]
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 2 (texActualR6LateStageCountMaterial W+3) (texActualR6LatePositiveRoomMaterial W) C.positive
    (texActualR6LatePositiveExitMaterial q W) _ z x y (Or.inr outPositive)]
  exact texActualR6MovingRangeSubSuffixExactRowMaterial W 2 (texActualR6LateStageCountMaterial W+3+32) (texActualR6LateZeroRoomMaterial W) C.zero
    (texActualR6LateZeroExitMaterial q W) _ i x y

/-- The chosen late range2 bank cannot alter any other fixed physical range. -/
theorem texActualR6LateRangeTwoOutsideMaterial {q a b:Nat} (W:TexActualR6CoreWidthsMaterial)
    (C:TexActualR6LateRangeTwoBanksMaterial W a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (z:Fin (texActualR6CoreExtraMaterial W)) (x:Fin a) (y:Fin b)
    (outside:z.val<texActualR6CoreOffsetMaterial W 2 ∨
      texActualR6CoreOffsetMaterial W 2+texActualR6CoreRangeWidthMaterial W 2≤z.val) :
    texActualR6LateRangeTwoDirectMaterial W C rest z x y=rest z x y := by
  have total : texActualR6CoreRangeWidthMaterial W 2=texActualR6LateStageCountMaterial W+3+32+10 := by
    change 61+11*W.lanes=15+(11*W.lanes+1)+3+32+10
    omega
  have outStage : z.val<texActualR6CoreOffsetMaterial W 2+0 ∨
      texActualR6CoreOffsetMaterial W 2+0+texActualR6LateStageCountMaterial W≤z.val := by
    rcases outside with lo|hi
    · left; omega
    · right; rw [total] at hi; omega
  have outChoice : z.val<texActualR6CoreOffsetMaterial W 2+(texActualR6LateStageCountMaterial W) ∨
      texActualR6CoreOffsetMaterial W 2+(texActualR6LateStageCountMaterial W)+3≤z.val := by
    rcases outside with lo|hi
    · left; omega
    · right; rw [total] at hi; omega
  have outPositive : z.val<texActualR6CoreOffsetMaterial W 2+(texActualR6LateStageCountMaterial W+3) ∨
      texActualR6CoreOffsetMaterial W 2+(texActualR6LateStageCountMaterial W+3)+32≤z.val := by
    rcases outside with lo|hi
    · left; omega
    · right; rw [total] at hi; omega
  have outZero : z.val<texActualR6CoreOffsetMaterial W 2+(texActualR6LateStageCountMaterial W+3+32) ∨
      texActualR6CoreOffsetMaterial W 2+(texActualR6LateStageCountMaterial W+3+32)+10≤z.val := by
    rcases outside with lo|hi
    · left; omega
    · right; rw [total] at hi; omega
  unfold texActualR6LateRangeTwoDirectMaterial
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 2 0 (texActualR6LateStageRoomMaterial W) C.stages
    (texActualR6LateStageExitMaterial q W) _ z x y outStage]
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 2 (texActualR6LateStageCountMaterial W) (texActualR6LateChoiceRoomMaterial W) C.choose
    (texActualR6LateChoiceExitMaterial q W) _ z x y outChoice]
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 2 (texActualR6LateStageCountMaterial W+3) (texActualR6LatePositiveRoomMaterial W) C.positive
    (texActualR6LatePositiveExitMaterial q W) _ z x y outPositive]
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 2 (texActualR6LateStageCountMaterial W+3+32) (texActualR6LateZeroRoomMaterial W) C.zero
    (texActualR6LateZeroExitMaterial q W) _ z x y outZero]

end TwoTapes.Physical.Preparation
