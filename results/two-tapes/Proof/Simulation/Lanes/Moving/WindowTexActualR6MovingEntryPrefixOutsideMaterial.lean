module
public import WindowTexActualR6MovingPrefixExactRowsMaterial
public import WindowTexActualR6MovingEntrySuffixMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Range17 is beyond every genuine earlier 9/16 moving
preparation descriptor. Its exact physical rows survive all the
prefix overlays already used by that same fixed suffix. -/
theorem texActualR6MovingEntryPrefixOutsideMaterial {q a b:Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (C:TexActualR6MovingPreparationBanksMaterial W.lanes a b)
    (incoming:Table (texActualMovingIncomingUniformCountMaterial W.lanes*(W.lanes-1+1)) a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i:Fin 26) (x:Fin a) (y:Fin b) :
    let z:=texActualR6RangeExtraIndexMaterial W 17 (Fin.cast (by rfl) i)
    texActualR6MovingPrefixSuffixMaterial W C incoming rest z x y=rest z x y := by
  intro z
  let d:=texActualR6MovingPrefixDescriptorMaterial (q:=q) W C incoming
  let d0:=d 0
  let d1:=d 1
  let d2:=d 2
  let d3:=d 3
  let s3:=texActualR6MovingPrefixDescriptorSuffixMaterial W d3 rest
  let s2:=texActualR6MovingPrefixDescriptorSuffixMaterial W d2 s3
  let s1:=texActualR6MovingPrefixDescriptorSuffixMaterial W d1 s2
  have zv:z.val=texActualR6CoreOffsetMaterial W 17+i.val:=rfl
  have sep9:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 9 17 (by decide)
  change texActualR6CoreOffsetMaterial W 9+((28+20)+14*(W.lanes-1+1))≤texActualR6CoreOffsetMaterial W 17 at sep9
  have sep16:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 16 17 (by decide)
  change texActualR6CoreOffsetMaterial W 16+(texActualMovingIncomingUniformCountMaterial W.lanes*(W.lanes-1+1))≤texActualR6CoreOffsetMaterial W 17 at sep16
  have b0:texActualR6CoreOffsetMaterial W d0.range.val+d0.off+d0.n≤z.val:=by
    change texActualR6CoreOffsetMaterial W 9+0+28≤z.val
    omega
  have b1:texActualR6CoreOffsetMaterial W d1.range.val+d1.off+d1.n≤z.val:=by
    change texActualR6CoreOffsetMaterial W 9+28+20≤z.val
    omega
  have b2:texActualR6CoreOffsetMaterial W d2.range.val+d2.off+d2.n≤z.val:=by
    change texActualR6CoreOffsetMaterial W 9+48+14*(W.lanes-1+1)≤z.val
    omega
  have b3:texActualR6CoreOffsetMaterial W d3.range.val+d3.off+d3.n≤z.val:=by
    change texActualR6CoreOffsetMaterial W 16+0+(texActualMovingIncomingUniformCountMaterial W.lanes*(W.lanes-1+1))≤z.val
    omega
  exact (texActualR6MovingPrefixDescriptorOutsideMaterial W d0 s1 z x y (Or.inr b0)).trans
    ((texActualR6MovingPrefixDescriptorOutsideMaterial W d1 s2 z x y (Or.inr b1)).trans
      ((texActualR6MovingPrefixDescriptorOutsideMaterial W d2 s3 z x y (Or.inr b2)).trans
        (texActualR6MovingPrefixDescriptorOutsideMaterial W d3 rest z x y (Or.inr b3))))

end TwoTapes.Physical.Preparation
