module
public import WindowTexActualR6MovingPostStaticBanksMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact literal moving post writeback bank rows, including
the original terminal retag at the producing row. -/
theorem texActualR6MovingPostWritebackExactRowMaterial {q a b k : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C : TexActualR6MovingPostBanksMaterial k a b)
    (rest : Fin (texActualR6CoreExtraMaterial W) → Fin a → Fin b → Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i : Fin (texActualR6MovingPostWritebackCountMaterial k)) (x : Fin a) (y : Fin b) :
    let z:=texActualR6RangeExtraIndexMaterial W 13 (texActualR6MovingPostSubLocalMaterial W 84 (by omega) i)
    let row:=C.writeback i x y
    texActualR6MovingPostSuffixMaterial W width C rest z x y=
      ⟨texActualR6MovingPostSubRetagMaterial q W 84 (by change 84+texActualR6MovingPostWritebackCountMaterial k≤W.movingWrite; omega)
        (fun j=>if j.val+2=texActualR6MovingPostWritebackCountMaterial k ∨ j.val+1=texActualR6MovingPostWritebackCountMaterial k then some (texActualR6CoreModeMaterial q W 13 ⟨84+texActualR6MovingPostWritebackCountMaterial k,by change 84+texActualR6MovingPostWritebackCountMaterial k<W.movingWrite; omega⟩) else none) row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro z row
  let wb:=texActualR6MovingPostWritebackCountMaterial k
  have size:W.movingWrite=112+wb:=width
  have zv:z.val=texActualR6CoreOffsetMaterial W 13+(84+i.val):=rfl
  have before0:texActualR6CoreOffsetMaterial W 13+0+49≤z.val:=by rw [zv]; omega
  have before1:texActualR6CoreOffsetMaterial W 13+49+6≤z.val:=by rw [zv]; omega
  have before2:texActualR6CoreOffsetMaterial W 13+55+2≤z.val:=by rw [zv]; omega
  have before3:texActualR6CoreOffsetMaterial W 13+57+17≤z.val:=by rw [zv]; omega
  have before4:texActualR6CoreOffsetMaterial W 13+74+10≤z.val:=by rw [zv]; omega
  unfold texActualR6MovingPostSuffixMaterial
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 0 _ C.success _ _ z x y (Or.inr before0)]
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 49 _ C.failedFlag _ _ z x y (Or.inr before1)]
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 55 _ C.lastFlag _ _ z x y (Or.inr before2)]
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 57 _ C.countdown _ _ z x y (Or.inr before3)]
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 74 _ C.wall _ _ z x y (Or.inr before4)]
  exact texActualR6MovingPostSubSuffixExactRowMaterial W 84 (by change 84+wb≤W.movingWrite; omega) C.writeback
    (fun j=>if j.val+2=wb ∨ j.val+1=wb then some (texActualR6CoreModeMaterial q W 13 ⟨84+wb,by change 84+wb<W.movingWrite; omega⟩) else none) _ i x y

/-- Exact literal moving post decision bank rows, including
the original terminal retag at the producing row. -/
theorem texActualR6MovingPostDecisionExactRowMaterial {q a b k : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C : TexActualR6MovingPostBanksMaterial k a b)
    (rest : Fin (texActualR6CoreExtraMaterial W) → Fin a → Fin b → Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i : Fin 20) (x : Fin a) (y : Fin b) :
    let z:=texActualR6RangeExtraIndexMaterial W 13 (texActualR6MovingPostSubLocalMaterial W (84+texActualR6MovingPostWritebackCountMaterial k) (by omega) i)
    let row:=C.decision i x y
    texActualR6MovingPostSuffixMaterial W width C rest z x y=
      ⟨texActualR6MovingPostSubRetagMaterial q W (84+texActualR6MovingPostWritebackCountMaterial k) (by omega)
        (fun j=>if j=15 then some (texActualR6CoreModeMaterial q W 13 ⟨104+texActualR6MovingPostWritebackCountMaterial k,by change 104+texActualR6MovingPostWritebackCountMaterial k<W.movingWrite; omega⟩) else if j=19 then some (texActualR6CoreModeMaterial q W 13 ⟨110+texActualR6MovingPostWritebackCountMaterial k,by change 110+texActualR6MovingPostWritebackCountMaterial k<W.movingWrite; omega⟩) else none) row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro z row
  let wb:=texActualR6MovingPostWritebackCountMaterial k
  have size:W.movingWrite=112+wb:=width
  have zv:z.val=texActualR6CoreOffsetMaterial W 13+((84+wb)+i.val):=rfl
  have before0:texActualR6CoreOffsetMaterial W 13+0+49≤z.val:=by rw [zv]; omega
  have before1:texActualR6CoreOffsetMaterial W 13+49+6≤z.val:=by rw [zv]; omega
  have before2:texActualR6CoreOffsetMaterial W 13+55+2≤z.val:=by rw [zv]; omega
  have before3:texActualR6CoreOffsetMaterial W 13+57+17≤z.val:=by rw [zv]; omega
  have before4:texActualR6CoreOffsetMaterial W 13+74+10≤z.val:=by rw [zv]; omega
  have before5:texActualR6CoreOffsetMaterial W 13+84+wb≤z.val:=by rw [zv]; omega
  unfold texActualR6MovingPostSuffixMaterial
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 0 _ C.success _ _ z x y (Or.inr before0)]
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 49 _ C.failedFlag _ _ z x y (Or.inr before1)]
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 55 _ C.lastFlag _ _ z x y (Or.inr before2)]
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 57 _ C.countdown _ _ z x y (Or.inr before3)]
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 74 _ C.wall _ _ z x y (Or.inr before4)]
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 84 _ C.writeback _ _ z x y (Or.inr before5)]
  exact texActualR6MovingPostSubSuffixExactRowMaterial W (84+wb) (by omega) C.decision
    (fun j=>if j=15 then some (texActualR6CoreModeMaterial q W 13 ⟨104+wb,by change 104+wb<W.movingWrite; omega⟩) else if j=19 then some (texActualR6CoreModeMaterial q W 13 ⟨110+wb,by change 110+wb<W.movingWrite; omega⟩) else none) _ i x y

end TwoTapes.Physical.Preparation
