module
public import WindowTexActualR6MovingEntryPrefixOutsideMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- No selected moving preparation descriptor changes a literal
earlier direct row. Exact static range separation only. -/
theorem texActualR6MovingPrefixSuffixBeforeNineMaterial {q a b:Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (C:TexActualR6MovingPreparationBanksMaterial W.lanes a b)
    (incoming:Table (texActualMovingIncomingUniformCountMaterial W.lanes*(W.lanes-1+1)) a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (z:Fin (texActualR6CoreExtraMaterial W)) (x:Fin a) (y:Fin b)
    (before9:z.val<texActualR6CoreOffsetMaterial W 9) (before16:z.val<texActualR6CoreOffsetMaterial W 16) :
    texActualR6MovingPrefixSuffixMaterial W C incoming rest z x y=rest z x y := by
  let d:=texActualR6MovingPrefixDescriptorMaterial (q:=q) W C incoming
  let d0:=d 0
  let d1:=d 1
  let d2:=d 2
  let d3:=d 3
  let s3:=texActualR6MovingPrefixDescriptorSuffixMaterial W d3 rest
  let s2:=texActualR6MovingPrefixDescriptorSuffixMaterial W d2 s3
  let s1:=texActualR6MovingPrefixDescriptorSuffixMaterial W d1 s2
  have b0:z.val<texActualR6CoreOffsetMaterial W d0.range.val+d0.off:=by
    change z.val<texActualR6CoreOffsetMaterial W 9+0
    omega
  have b1:z.val<texActualR6CoreOffsetMaterial W d1.range.val+d1.off:=by
    change z.val<texActualR6CoreOffsetMaterial W 9+28
    omega
  have b2:z.val<texActualR6CoreOffsetMaterial W d2.range.val+d2.off:=by
    change z.val<texActualR6CoreOffsetMaterial W 9+48
    omega
  have b3:z.val<texActualR6CoreOffsetMaterial W d3.range.val+d3.off:=by
    change z.val<texActualR6CoreOffsetMaterial W 16+0
    omega
  exact (texActualR6MovingPrefixDescriptorOutsideMaterial W d0 s1 z x y (Or.inl b0)).trans
    ((texActualR6MovingPrefixDescriptorOutsideMaterial W d1 s2 z x y (Or.inl b1)).trans
      ((texActualR6MovingPrefixDescriptorOutsideMaterial W d2 s3 z x y (Or.inl b2)).trans
        (texActualR6MovingPrefixDescriptorOutsideMaterial W d3 rest z x y (Or.inl b3))))

end TwoTapes.Physical.Preparation
