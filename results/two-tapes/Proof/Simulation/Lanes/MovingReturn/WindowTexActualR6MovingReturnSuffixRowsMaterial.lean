module
public import WindowTexActualR6MovingReturnSuffixMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualR6MovingReturnBodyRoomMaterial (W : TexActualR6CoreWidthsMaterial) {K k : Nat}
    (width : W.movingCopy=texOriginalActualMovingFullReturnCount K k+20) :
    0+texOriginalActualMovingFullReturnCount K k≤texActualR6CoreRangeWidthMaterial W 10 := by
  change 0+texOriginalActualMovingFullReturnCount K k≤W.movingCopy
  rw [width]
  omega

theorem texActualR6MovingReturnDecisionRoomMaterial (W : TexActualR6CoreWidthsMaterial) {K k : Nat}
    (width : W.movingCopy=texOriginalActualMovingFullReturnCount K k+20) :
    texOriginalActualMovingFullReturnCount K k+20≤texActualR6CoreRangeWidthMaterial W 10 := by
  change texOriginalActualMovingFullReturnCount K k+20≤W.movingCopy
  rw [width]

theorem texActualR6MovingReturnBodySuffixExactMaterial {q a b K k : Nat} (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingCopy=texOriginalActualMovingFullReturnCount K k+20)
    (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1))
    (body : Table (texOriginalActualMovingFullReturnCount K k) a b) (decision : Table 20 a b)
    (rest : Fin (texActualR6CoreExtraMaterial W) → Fin a → Fin b → Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i : Fin (texOriginalActualMovingFullReturnCount K k)) (x : Fin a) (y : Fin b) :
    let room:=texActualR6MovingReturnBodyRoomMaterial W width
    let z:=texActualR6RangeExtraIndexMaterial W 10 (texActualR6MovingRangeSubLocalMaterial W 10 0 room i)
    let row:=body i x y
    texActualR6MovingReturnSuffixMaterial W width fitWidth postWidth body decision rest z x y=
      ⟨texActualR6MovingRangeSubRetagMaterial q W 10 0 room (texActualR6MovingReturnExitMaterial q W width) row.state,
        row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro room z row
  let later:=texActualR6MovingRangeSubSuffixMaterial W 10 (texOriginalActualMovingFullReturnCount K k)
    (texActualR6MovingReturnDecisionRoomMaterial W width) decision
    (texActualR6MovingReturnDecisionExitMaterial q W fitWidth postWidth) rest
  exact texActualR6MovingRangeSubSuffixExactRowMaterial W 10 0 room body
    (texActualR6MovingReturnExitMaterial q W width) later i x y

theorem texActualR6MovingReturnDecisionSuffixExactMaterial {q a b K k : Nat} (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingCopy=texOriginalActualMovingFullReturnCount K k+20)
    (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1))
    (body : Table (texOriginalActualMovingFullReturnCount K k) a b) (decision : Table 20 a b)
    (rest : Fin (texActualR6CoreExtraMaterial W) → Fin a → Fin b → Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i : Fin 20) (x : Fin a) (y : Fin b) :
    let count:=texOriginalActualMovingFullReturnCount K k
    let room:=texActualR6MovingReturnDecisionRoomMaterial W width
    let z:=texActualR6RangeExtraIndexMaterial W 10 (texActualR6MovingRangeSubLocalMaterial W 10 count room i)
    let row:=decision i x y
    texActualR6MovingReturnSuffixMaterial W width fitWidth postWidth body decision rest z x y=
      ⟨texActualR6MovingRangeSubRetagMaterial q W 10 count room (texActualR6MovingReturnDecisionExitMaterial q W fitWidth postWidth) row.state,
        row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro count room z row
  let later:=texActualR6MovingRangeSubSuffixMaterial W 10 count room decision
    (texActualR6MovingReturnDecisionExitMaterial q W fitWidth postWidth) rest
  have pose : z.val=texActualR6CoreOffsetMaterial W 10+(count+i.val) := rfl
  have out : z.val<texActualR6CoreOffsetMaterial W 10+0 ∨
      texActualR6CoreOffsetMaterial W 10+0+count≤z.val := Or.inr (by rw [pose]; omega)
  have skip : texActualR6MovingReturnSuffixMaterial W width fitWidth postWidth body decision rest z x y=later z x y :=
    texActualR6MovingRangeSubSuffixOutsideMaterial W 10 0 (texActualR6MovingReturnBodyRoomMaterial W width)
      body (texActualR6MovingReturnExitMaterial q W width) later z x y out
  rw [skip]
  exact texActualR6MovingRangeSubSuffixExactRowMaterial W 10 count room decision
    (texActualR6MovingReturnDecisionExitMaterial q W fitWidth postWidth) rest i x y

theorem texActualR6MovingReturnSuffixOutsideMaterial {q a b K k : Nat} (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingCopy=texOriginalActualMovingFullReturnCount K k+20)
    (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1))
    (body : Table (texOriginalActualMovingFullReturnCount K k) a b) (decision : Table 20 a b)
    (rest : Fin (texActualR6CoreExtraMaterial W) → Fin a → Fin b → Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (z : Fin (texActualR6CoreExtraMaterial W)) (x : Fin a) (y : Fin b)
    (outside : z.val<texActualR6CoreOffsetMaterial W 10 ∨ texActualR6CoreOffsetMaterial W 10+W.movingCopy≤z.val) :
    texActualR6MovingReturnSuffixMaterial W width fitWidth postWidth body decision rest z x y=rest z x y := by
  let count:=texOriginalActualMovingFullReturnCount K k
  let later:=texActualR6MovingRangeSubSuffixMaterial W 10 count (texActualR6MovingReturnDecisionRoomMaterial W width) decision
    (texActualR6MovingReturnDecisionExitMaterial q W fitWidth postWidth) rest
  have whole : z.val<texActualR6CoreOffsetMaterial W 10 ∨ texActualR6CoreOffsetMaterial W 10+count+20≤z.val := by
    rw [width] at outside
    dsimp [count]
    omega
  have outBody : z.val<texActualR6CoreOffsetMaterial W 10+0 ∨
      texActualR6CoreOffsetMaterial W 10+0+count≤z.val := by omega
  have outDecision : z.val<texActualR6CoreOffsetMaterial W 10+count ∨
      texActualR6CoreOffsetMaterial W 10+count+20≤z.val := by omega
  have skip : texActualR6MovingReturnSuffixMaterial W width fitWidth postWidth body decision rest z x y=later z x y :=
    texActualR6MovingRangeSubSuffixOutsideMaterial W 10 0 (texActualR6MovingReturnBodyRoomMaterial W width)
      body (texActualR6MovingReturnExitMaterial q W width) later z x y outBody
  rw [skip]
  exact texActualR6MovingRangeSubSuffixOutsideMaterial W 10 count (texActualR6MovingReturnDecisionRoomMaterial W width)
    decision (texActualR6MovingReturnDecisionExitMaterial q W fitWidth postWidth) rest z x y outDecision

end TwoTapes.Physical.Preparation
