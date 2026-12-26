module
public import WindowTexActualR6MovingPostStaticBanksMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The genuine nine existing post subbanks leave every other
fixed R6 range untouched. This is needed to insert the original
range9/16 moving preparation at the same P's remaining suffix. -/
theorem texActualR6MovingPostSuffixOutsideMaterial {q a b k : Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (width:W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C:TexActualR6MovingPostBanksMaterial k a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (z:Fin (texActualR6CoreExtraMaterial W)) (x:Fin a) (y:Fin b)
    (outside:z.val<texActualR6CoreOffsetMaterial W 13∨texActualR6CoreOffsetMaterial W 13+W.movingWrite≤z.val) :
    texActualR6MovingPostSuffixMaterial W width C rest z x y=rest z x y := by
  have sub(off n:Nat)(room:off+n≤W.movingWrite):
      z.val<texActualR6CoreOffsetMaterial W 13+off∨texActualR6CoreOffsetMaterial W 13+off+n≤z.val:=by
    rcases outside with h|h
    · left; omega
    · right; omega
  unfold texActualR6MovingPostSuffixMaterial
  dsimp only
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 0 _ _ _ _ z x y (sub 0 49 (by omega))]
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 49 _ _ _ _ z x y (sub 49 6 (by omega))]
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 55 _ _ _ _ z x y (sub 55 2 (by omega))]
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 57 _ _ _ _ z x y (sub 57 17 (by omega))]
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 74 _ _ _ _ z x y (sub 74 10 (by omega))]
  refine Eq.trans (texActualR6MovingPostSubSuffixOutsideMaterial W 84 _ _ _ _ z x y (sub 84 (texActualR6MovingPostWritebackCountMaterial k) (by omega))) ?_
  refine Eq.trans (texActualR6MovingPostSubSuffixOutsideMaterial W (84+texActualR6MovingPostWritebackCountMaterial k) _ _ _ _ z x y (sub (84+texActualR6MovingPostWritebackCountMaterial k) 20 (by omega))) ?_
  refine Eq.trans (texActualR6MovingPostSubSuffixOutsideMaterial W (104+texActualR6MovingPostWritebackCountMaterial k) _ _ _ _ z x y (sub (104+texActualR6MovingPostWritebackCountMaterial k) 6 (by omega))) ?_
  exact texActualR6MovingPostSubSuffixOutsideMaterial W (110+texActualR6MovingPostWritebackCountMaterial k) _ _ _ _ z x y (sub (110+texActualR6MovingPostWritebackCountMaterial k) 2 (by omega))

end TwoTapes.Physical.Preparation
