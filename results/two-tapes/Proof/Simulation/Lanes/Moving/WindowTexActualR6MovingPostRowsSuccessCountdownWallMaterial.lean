module
public import WindowTexActualR6MovingPostStaticBanksMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact literal moving post success bank rows, including
the original terminal retag at the producing row. -/
theorem texActualR6MovingPostSuccessExactRowMaterial {q a b k : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C : TexActualR6MovingPostBanksMaterial k a b)
    (rest : Fin (texActualR6CoreExtraMaterial W) → Fin a → Fin b → Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i : Fin 49) (x : Fin a) (y : Fin b) :
    let z:=texActualR6RangeExtraIndexMaterial W 13 (texActualR6MovingPostSubLocalMaterial W 0 (by omega) i)
    let row:=C.success i x y
    texActualR6MovingPostSuffixMaterial W width C rest z x y=
      ⟨texActualR6MovingPostSubRetagMaterial q W 0 (by omega)
        (fun j=>if j=48 then some (texActualR6MovingCurrentDecisionModeMaterial q W) else none) row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro z row
  unfold texActualR6MovingPostSuffixMaterial
  exact texActualR6MovingPostSubSuffixExactRowMaterial W 0 (by omega) C.success
    (fun j=>if j=48 then some (texActualR6MovingCurrentDecisionModeMaterial q W) else none) _ i x y

/-- Exact literal moving post countdown bank rows, including
the original terminal retag at the producing row. -/
theorem texActualR6MovingPostCountdownExactRowMaterial {q a b k : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C : TexActualR6MovingPostBanksMaterial k a b)
    (rest : Fin (texActualR6CoreExtraMaterial W) → Fin a → Fin b → Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i : Fin 17) (x : Fin a) (y : Fin b) :
    let z:=texActualR6RangeExtraIndexMaterial W 13 (texActualR6MovingPostSubLocalMaterial W 57 (by omega) i)
    let row:=C.countdown i x y
    texActualR6MovingPostSuffixMaterial W width C rest z x y=
      ⟨texActualR6MovingPostSubRetagMaterial q W 57 (by omega)
        (fun j=>if j=15 then some (texActualR6CoreModeMaterial q W 13 ⟨74,by change 74<W.movingWrite; omega⟩) else none) row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro z row
  have zv:z.val=texActualR6CoreOffsetMaterial W 13+(57+i.val):=rfl
  have before0:texActualR6CoreOffsetMaterial W 13+0+49≤z.val:=by rw [zv]; omega
  have before1:texActualR6CoreOffsetMaterial W 13+49+6≤z.val:=by rw [zv]; omega
  have before2:texActualR6CoreOffsetMaterial W 13+55+2≤z.val:=by rw [zv]; omega
  unfold texActualR6MovingPostSuffixMaterial
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 0 _ C.success _ _ z x y (Or.inr before0)]
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 49 _ C.failedFlag _ _ z x y (Or.inr before1)]
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 55 _ C.lastFlag _ _ z x y (Or.inr before2)]
  exact texActualR6MovingPostSubSuffixExactRowMaterial W 57 (by omega) C.countdown
    (fun j=>if j=15 then some (texActualR6CoreModeMaterial q W 13 ⟨74,by change 74<W.movingWrite; omega⟩) else none) _ i x y

/-- Exact literal moving post wall bank rows, including
the original terminal retag at the producing row. -/
theorem texActualR6MovingPostWallExactRowMaterial {q a b k : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C : TexActualR6MovingPostBanksMaterial k a b)
    (rest : Fin (texActualR6CoreExtraMaterial W) → Fin a → Fin b → Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i : Fin 10) (x : Fin a) (y : Fin b) :
    let z:=texActualR6RangeExtraIndexMaterial W 13 (texActualR6MovingPostSubLocalMaterial W 74 (by omega) i)
    let row:=C.wall i x y
    texActualR6MovingPostSuffixMaterial W width C rest z x y=
      ⟨texActualR6MovingPostSubRetagMaterial q W 74 (by omega)
        (fun j=>if j=9 then some (texActualR6CoreModeMaterial q W 13 ⟨84,by change 84<W.movingWrite; omega⟩) else none) row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro z row
  have zv:z.val=texActualR6CoreOffsetMaterial W 13+(74+i.val):=rfl
  have before0:texActualR6CoreOffsetMaterial W 13+0+49≤z.val:=by rw [zv]; omega
  have before1:texActualR6CoreOffsetMaterial W 13+49+6≤z.val:=by rw [zv]; omega
  have before2:texActualR6CoreOffsetMaterial W 13+55+2≤z.val:=by rw [zv]; omega
  have before3:texActualR6CoreOffsetMaterial W 13+57+17≤z.val:=by rw [zv]; omega
  unfold texActualR6MovingPostSuffixMaterial
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 0 _ C.success _ _ z x y (Or.inr before0)]
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 49 _ C.failedFlag _ _ z x y (Or.inr before1)]
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 55 _ C.lastFlag _ _ z x y (Or.inr before2)]
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 57 _ C.countdown _ _ z x y (Or.inr before3)]
  exact texActualR6MovingPostSubSuffixExactRowMaterial W 74 (by omega) C.wall
    (fun j=>if j=9 then some (texActualR6CoreModeMaterial q W 13 ⟨84,by change 84<W.movingWrite; omega⟩) else none) _ i x y

end TwoTapes.Physical.Preparation
