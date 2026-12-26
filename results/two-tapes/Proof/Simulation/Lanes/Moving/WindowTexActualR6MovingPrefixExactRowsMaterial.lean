module
public import WindowTexActualR6MovingPrefixStaticMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualR6MovingPrefixDescriptorExactRowMaterial {q a b : Nat}
    (W:TexActualR6CoreWidthsMaterial) (B:TexActualR6MovingPrefixDescriptorMaterial q W a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i:Fin B.n) (x:Fin a) (y:Fin b) :
    let z:=texActualR6RangeExtraIndexMaterial W B.range (texActualR6MovingRangeSubLocalMaterial W B.range B.off B.room i)
    let row:=B.bank i x y
    texActualR6MovingPrefixDescriptorSuffixMaterial W B rest z x y=
      ⟨texActualR6MovingRangeSubRetagMaterial q W B.range B.off B.room B.exit row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  exact texActualR6MovingRangeSubSuffixExactRowMaterial W B.range B.off B.room B.bank B.exit rest i x y

theorem texActualR6MovingPrefixDescriptorOutsideMaterial {q a b : Nat}
    (W:TexActualR6CoreWidthsMaterial) (B:TexActualR6MovingPrefixDescriptorMaterial q W a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (z:Fin (texActualR6CoreExtraMaterial W)) (x:Fin a) (y:Fin b)
    (outside:z.val<texActualR6CoreOffsetMaterial W B.range.val+B.off∨texActualR6CoreOffsetMaterial W B.range.val+B.off+B.n≤z.val) :
    texActualR6MovingPrefixDescriptorSuffixMaterial W B rest z x y=rest z x y := by
  exact texActualR6MovingRangeSubSuffixOutsideMaterial W B.range B.off B.room B.bank B.exit rest z x y outside

/-- Every exact physical descriptor row is retained in the combined
fixed ranges, with the literal original producing target only. -/
theorem texActualR6MovingPrefixSuffixExactRowMaterial {q a b : Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (C:TexActualR6MovingPreparationBanksMaterial W.lanes a b)
    (incoming:Table (texActualMovingIncomingUniformCountMaterial W.lanes*(W.lanes-1+1)) a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (id:Fin 4) :
    let B:=texActualR6MovingPrefixDescriptorMaterial (q:=q) W C incoming id
    ∀ (i:Fin B.n) x y,
      let z:=texActualR6RangeExtraIndexMaterial W B.range (texActualR6MovingRangeSubLocalMaterial W B.range B.off B.room i)
      let row:=B.bank i x y
      texActualR6MovingPrefixSuffixMaterial W C incoming rest z x y=
        ⟨texActualR6MovingRangeSubRetagMaterial q W B.range B.off B.room B.exit row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  let d:=texActualR6MovingPrefixDescriptorMaterial (q:=q) W C incoming
  let d0:=d 0
  let d1:=d 1
  let d2:=d 2
  let d3:=d 3
  let s3:=texActualR6MovingPrefixDescriptorSuffixMaterial W d3 rest
  let s2:=texActualR6MovingPrefixDescriptorSuffixMaterial W d2 s3
  let s1:=texActualR6MovingPrefixDescriptorSuffixMaterial W d1 s2
  have vals:id.val=0∨id.val=1∨id.val=2∨id.val=3:=by have h:=id.isLt; omega
  rcases vals with z0|z1|z2|z3
  · have eq:id=(0:Fin 4):=Fin.ext z0
    subst id
    intro B i x y z row
    exact texActualR6MovingPrefixDescriptorExactRowMaterial W d0 s1 i x y
  · have eq:id=(1:Fin 4):=Fin.ext z1
    subst id
    intro B i x y z row
    have val:z.val=texActualR6CoreOffsetMaterial W 9+(28+i.val):=rfl
    have before0:z.val<texActualR6CoreOffsetMaterial W d0.range.val+d0.off∨texActualR6CoreOffsetMaterial W d0.range.val+d0.off+d0.n≤z.val:=by
      right
      change texActualR6CoreOffsetMaterial W 9+0+28≤z.val
      omega
    exact (texActualR6MovingPrefixDescriptorOutsideMaterial W d0 s1 z x y before0).trans
      (texActualR6MovingPrefixDescriptorExactRowMaterial W d1 s2 i x y)
  · have eq:id=(2:Fin 4):=Fin.ext z2
    subst id
    intro B i x y z row
    have val:z.val=texActualR6CoreOffsetMaterial W 9+(48+i.val):=rfl
    have before0:z.val<texActualR6CoreOffsetMaterial W d0.range.val+d0.off∨texActualR6CoreOffsetMaterial W d0.range.val+d0.off+d0.n≤z.val:=by
      right
      change texActualR6CoreOffsetMaterial W 9+0+28≤z.val
      omega
    have before1:z.val<texActualR6CoreOffsetMaterial W d1.range.val+d1.off∨texActualR6CoreOffsetMaterial W d1.range.val+d1.off+d1.n≤z.val:=by
      right
      change texActualR6CoreOffsetMaterial W 9+28+20≤z.val
      omega
    exact (texActualR6MovingPrefixDescriptorOutsideMaterial W d0 s1 z x y before0).trans
      ((texActualR6MovingPrefixDescriptorOutsideMaterial W d1 s2 z x y before1).trans
        (texActualR6MovingPrefixDescriptorExactRowMaterial W d2 s3 i x y))
  · have eq:id=(3:Fin 4):=Fin.ext z3
    subst id
    intro B i x y z row
    have val:z.val=texActualR6CoreOffsetMaterial W 16+(0+i.val):=rfl
    have sep:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 9 16 (by decide)
    change texActualR6CoreOffsetMaterial W 9+((28+20)+14*(W.lanes-1+1))≤texActualR6CoreOffsetMaterial W 16 at sep
    have before0:z.val<texActualR6CoreOffsetMaterial W d0.range.val+d0.off∨texActualR6CoreOffsetMaterial W d0.range.val+d0.off+d0.n≤z.val:=by
      right
      change texActualR6CoreOffsetMaterial W 9+0+28≤z.val
      omega
    have before1:z.val<texActualR6CoreOffsetMaterial W d1.range.val+d1.off∨texActualR6CoreOffsetMaterial W d1.range.val+d1.off+d1.n≤z.val:=by
      right
      change texActualR6CoreOffsetMaterial W 9+28+20≤z.val
      omega
    have before2:z.val<texActualR6CoreOffsetMaterial W d2.range.val+d2.off∨texActualR6CoreOffsetMaterial W d2.range.val+d2.off+d2.n≤z.val:=by
      right
      change texActualR6CoreOffsetMaterial W 9+48+14*(W.lanes-1+1)≤z.val
      omega
    exact (texActualR6MovingPrefixDescriptorOutsideMaterial W d0 s1 z x y before0).trans
      ((texActualR6MovingPrefixDescriptorOutsideMaterial W d1 s2 z x y before1).trans
        ((texActualR6MovingPrefixDescriptorOutsideMaterial W d2 s3 z x y before2).trans
         (texActualR6MovingPrefixDescriptorExactRowMaterial W d3 rest i x y)))

end TwoTapes.Physical.Preparation
