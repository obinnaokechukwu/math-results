module
public import WindowTexActualR6MovingPostPieceChainMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualMovingPostPieceProperRetagMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial) {n:Nat}
    (off:Nat) (room:off+n≤W.movingWrite)
    (exit:Fin n→Option (Fin (q+texActualR6CoreExtraMaterial W))) (i:Fin n)
    (noneExit:exit i=none):
    texActualR6MovingPostSubRetagMaterial q W off room exit i≠texActualR6ReturnedModeMaterial q W := by
  unfold texActualR6MovingPostSubRetagMaterial
  rw [noneExit]
  exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 13 (by decide)
    (texActualR6MovingPostSubLocalMaterial W off room i)).2.1

end TwoTapes.Physical.Preparation
