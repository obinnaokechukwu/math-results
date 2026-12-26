module
public import WindowTexActualR6LateCodeThreeRangeOneDirectMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualR6LateCodeThreePrepareExactRowMaterial {q a b:Nat} (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (C:TexActualLateCodeThreeBanksMaterial W.lanes a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i:Fin 15) (x:Fin a) (y:Fin b) :
    let loc:=texActualR6MovingRangeSubLocalMaterial W 1 0 (texActualR6LateCodeThreePrepareRoomMaterial W) i
    let z:=texActualR6RangeExtraIndexMaterial W 1 loc
    let row:=C.prepared i x y
    texActualR6LateCodeThreeRangeOneDirectMaterial W hk C rest z x y=
      ⟨texActualR6MovingRangeSubRetagMaterial q W 1 0 (texActualR6LateCodeThreePrepareRoomMaterial W)
        (texActualR6LateCodeThreePrepareExitMaterial q W) row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro loc z row
  unfold texActualR6LateCodeThreeRangeOneDirectMaterial
  exact texActualR6MovingRangeSubSuffixExactRowMaterial W 1 0 (texActualR6LateCodeThreePrepareRoomMaterial W)
    C.prepared (texActualR6LateCodeThreePrepareExitMaterial q W) _ i x y

theorem texActualR6LateCodeThreeChooseExactRowMaterial {q a b:Nat} (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (C:TexActualLateCodeThreeBanksMaterial W.lanes a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i:Fin 3) (x:Fin a) (y:Fin b) :
    let loc:=texActualR6MovingRangeSubLocalMaterial W 1 15 (texActualR6LateCodeThreeChooseRoomMaterial W) i
    let z:=texActualR6RangeExtraIndexMaterial W 1 loc
    let row:=C.choose i x y
    texActualR6LateCodeThreeRangeOneDirectMaterial W hk C rest z x y=
      ⟨texActualR6MovingRangeSubRetagMaterial q W 1 15 (texActualR6LateCodeThreeChooseRoomMaterial W)
        (texActualR6LateCodeThreeChooseExitMaterial q W) row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro loc z row
  have zval:z.val=texActualR6CoreOffsetMaterial W 1+(15+i.val) := rfl
  unfold texActualR6LateCodeThreeRangeOneDirectMaterial
  have afterPrepare:texActualR6CoreOffsetMaterial W 1+0+15≤z.val := by rw [zval]; omega
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 1 0 (texActualR6LateCodeThreePrepareRoomMaterial W)
    C.prepared (texActualR6LateCodeThreePrepareExitMaterial q W) _ z x y (Or.inr afterPrepare)]
  exact texActualR6MovingRangeSubSuffixExactRowMaterial W 1 15 (texActualR6LateCodeThreeChooseRoomMaterial W)
    C.choose (texActualR6LateCodeThreeChooseExitMaterial q W) _ i x y

theorem texActualR6LateCodeThreePositiveExactRowMaterial {q a b:Nat} (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (C:TexActualLateCodeThreeBanksMaterial W.lanes a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i:Fin 17) (x:Fin a) (y:Fin b) :
    let loc:=texActualR6MovingRangeSubLocalMaterial W 1 18 (texActualR6LateCodeThreePositiveRoomMaterial W) i
    let z:=texActualR6RangeExtraIndexMaterial W 1 loc
    let row:=C.positive i x y
    texActualR6LateCodeThreeRangeOneDirectMaterial W hk C rest z x y=
      ⟨texActualR6MovingRangeSubRetagMaterial q W 1 18 (texActualR6LateCodeThreePositiveRoomMaterial W)
        (texActualR6LateCodeThreePositiveExitMaterial q W hk) row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro loc z row
  have zval:z.val=texActualR6CoreOffsetMaterial W 1+(18+i.val) := rfl
  unfold texActualR6LateCodeThreeRangeOneDirectMaterial
  have afterPrepare:texActualR6CoreOffsetMaterial W 1+0+15≤z.val := by rw [zval]; omega
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 1 0 (texActualR6LateCodeThreePrepareRoomMaterial W)
    C.prepared (texActualR6LateCodeThreePrepareExitMaterial q W) _ z x y (Or.inr afterPrepare)]
  have afterChoose:texActualR6CoreOffsetMaterial W 1+15+3≤z.val := by rw [zval]; omega
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 1 15 (texActualR6LateCodeThreeChooseRoomMaterial W)
    C.choose (texActualR6LateCodeThreeChooseExitMaterial q W) _ z x y (Or.inr afterChoose)]
  exact texActualR6MovingRangeSubSuffixExactRowMaterial W 1 18 (texActualR6LateCodeThreePositiveRoomMaterial W)
    C.positive (texActualR6LateCodeThreePositiveExitMaterial q W hk) _ i x y

theorem texActualR6LateCodeThreeZeroExactRowMaterial {q a b:Nat} (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (C:TexActualLateCodeThreeBanksMaterial W.lanes a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i:Fin 15) (x:Fin a) (y:Fin b) :
    let loc:=texActualR6MovingRangeSubLocalMaterial W 1 35 (texActualR6LateCodeThreeZeroRoomMaterial W) i
    let z:=texActualR6RangeExtraIndexMaterial W 1 loc
    let row:=C.zero i x y
    texActualR6LateCodeThreeRangeOneDirectMaterial W hk C rest z x y=
      ⟨texActualR6MovingRangeSubRetagMaterial q W 1 35 (texActualR6LateCodeThreeZeroRoomMaterial W)
        (texActualR6LateCodeThreeZeroExitMaterial q W hk) row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro loc z row
  have zval:z.val=texActualR6CoreOffsetMaterial W 1+(35+i.val) := rfl
  unfold texActualR6LateCodeThreeRangeOneDirectMaterial
  have afterPrepare:texActualR6CoreOffsetMaterial W 1+0+15≤z.val := by rw [zval]; omega
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 1 0 (texActualR6LateCodeThreePrepareRoomMaterial W)
    C.prepared (texActualR6LateCodeThreePrepareExitMaterial q W) _ z x y (Or.inr afterPrepare)]
  have afterChoose:texActualR6CoreOffsetMaterial W 1+15+3≤z.val := by rw [zval]; omega
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 1 15 (texActualR6LateCodeThreeChooseRoomMaterial W)
    C.choose (texActualR6LateCodeThreeChooseExitMaterial q W) _ z x y (Or.inr afterChoose)]
  have afterPositive:texActualR6CoreOffsetMaterial W 1+18+17≤z.val := by rw [zval]; omega
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 1 18 (texActualR6LateCodeThreePositiveRoomMaterial W)
    C.positive (texActualR6LateCodeThreePositiveExitMaterial q W hk) _ z x y (Or.inr afterPositive)]
  exact texActualR6MovingRangeSubSuffixExactRowMaterial W 1 35 (texActualR6LateCodeThreeZeroRoomMaterial W)
    C.zero (texActualR6LateCodeThreeZeroExitMaterial q W hk) _ i x y

theorem texActualR6LateCodeThreeWriterExactRowMaterial {q a b:Nat} (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (C:TexActualLateCodeThreeBanksMaterial W.lanes a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i:Fin (11*W.lanes+1)) (x:Fin a) (y:Fin b) :
    let loc:=texActualR6MovingRangeSubLocalMaterial W 1 50 (texActualR6LateCodeThreeWriterRoomMaterial W) i
    let z:=texActualR6RangeExtraIndexMaterial W 1 loc
    let row:=C.writer i x y
    texActualR6LateCodeThreeRangeOneDirectMaterial W hk C rest z x y=
      ⟨texActualR6MovingRangeSubRetagMaterial q W 1 50 (texActualR6LateCodeThreeWriterRoomMaterial W)
        (texActualR6LateCodeThreeWriterExitMaterial q W) row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro loc z row
  have zval:z.val=texActualR6CoreOffsetMaterial W 1+(50+i.val) := rfl
  unfold texActualR6LateCodeThreeRangeOneDirectMaterial
  have afterPrepare:texActualR6CoreOffsetMaterial W 1+0+15≤z.val := by rw [zval]; omega
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 1 0 (texActualR6LateCodeThreePrepareRoomMaterial W)
    C.prepared (texActualR6LateCodeThreePrepareExitMaterial q W) _ z x y (Or.inr afterPrepare)]
  have afterChoose:texActualR6CoreOffsetMaterial W 1+15+3≤z.val := by rw [zval]; omega
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 1 15 (texActualR6LateCodeThreeChooseRoomMaterial W)
    C.choose (texActualR6LateCodeThreeChooseExitMaterial q W) _ z x y (Or.inr afterChoose)]
  have afterPositive:texActualR6CoreOffsetMaterial W 1+18+17≤z.val := by rw [zval]; omega
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 1 18 (texActualR6LateCodeThreePositiveRoomMaterial W)
    C.positive (texActualR6LateCodeThreePositiveExitMaterial q W hk) _ z x y (Or.inr afterPositive)]
  have afterZero:texActualR6CoreOffsetMaterial W 1+35+15≤z.val := by rw [zval]; omega
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 1 35 (texActualR6LateCodeThreeZeroRoomMaterial W)
    C.zero (texActualR6LateCodeThreeZeroExitMaterial q W hk) _ z x y (Or.inr afterZero)]
  exact texActualR6MovingRangeSubSuffixExactRowMaterial W 1 50 (texActualR6LateCodeThreeWriterRoomMaterial W)
    C.writer (texActualR6LateCodeThreeWriterExitMaterial q W) _ i x y

/-- All other direct rows, including branch19, are unchanged. -/
theorem texActualR6LateCodeThreeOutsideMaterial {q a b:Nat} (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (C:TexActualLateCodeThreeBanksMaterial W.lanes a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (z:Fin (texActualR6CoreExtraMaterial W)) (x:Fin a) (y:Fin b)
    (outside:z.val<texActualR6CoreOffsetMaterial W 1 ∨
      texActualR6CoreOffsetMaterial W 1+50+(11*W.lanes+1)≤z.val) :
    texActualR6LateCodeThreeRangeOneDirectMaterial W hk C rest z x y=rest z x y := by
  unfold texActualR6LateCodeThreeRangeOneDirectMaterial
  have awayPrepare:z.val<texActualR6CoreOffsetMaterial W 1+0 ∨
      texActualR6CoreOffsetMaterial W 1+0+15≤z.val := by
    rcases outside with left|right
    · left; omega
    · right; omega
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 1 0 (texActualR6LateCodeThreePrepareRoomMaterial W)
    C.prepared (texActualR6LateCodeThreePrepareExitMaterial q W) _ z x y awayPrepare]
  have awayChoose:z.val<texActualR6CoreOffsetMaterial W 1+15 ∨
      texActualR6CoreOffsetMaterial W 1+15+3≤z.val := by
    rcases outside with left|right
    · left; omega
    · right; omega
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 1 15 (texActualR6LateCodeThreeChooseRoomMaterial W)
    C.choose (texActualR6LateCodeThreeChooseExitMaterial q W) _ z x y awayChoose]
  have awayPositive:z.val<texActualR6CoreOffsetMaterial W 1+18 ∨
      texActualR6CoreOffsetMaterial W 1+18+17≤z.val := by
    rcases outside with left|right
    · left; omega
    · right; omega
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 1 18 (texActualR6LateCodeThreePositiveRoomMaterial W)
    C.positive (texActualR6LateCodeThreePositiveExitMaterial q W hk) _ z x y awayPositive]
  have awayZero:z.val<texActualR6CoreOffsetMaterial W 1+35 ∨
      texActualR6CoreOffsetMaterial W 1+35+15≤z.val := by
    rcases outside with left|right
    · left; omega
    · right; omega
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 1 35 (texActualR6LateCodeThreeZeroRoomMaterial W)
    C.zero (texActualR6LateCodeThreeZeroExitMaterial q W hk) _ z x y awayZero]
  have awayWriter:z.val<texActualR6CoreOffsetMaterial W 1+50 ∨
      texActualR6CoreOffsetMaterial W 1+50+(11*W.lanes+1)≤z.val := by
    rcases outside with left|right
    · left; omega
    · right; omega
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 1 50 (texActualR6LateCodeThreeWriterRoomMaterial W)
    C.writer (texActualR6LateCodeThreeWriterExitMaterial q W) _ z x y awayWriter]

end TwoTapes.Physical.Preparation
