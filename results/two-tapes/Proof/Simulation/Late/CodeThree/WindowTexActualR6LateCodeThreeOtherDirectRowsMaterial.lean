module
public import WindowTexActualR6LateCodeThreeRangeOneRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The real code3 range-one overlay preserves every
other physical core direct range byte for byte. This is the same
chosen direct continuation, not a distinct controller after a child. -/
theorem texActualR6LateCodeThreeOtherDirectRowsMaterial {q a b:Nat}
    (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes) (C:TexActualLateCodeThreeBanksMaterial W.lanes a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i:Fin 23) (away:i.val≠1) (loc:Fin (texActualR6CoreRangeWidthMaterial W i.val))
    (x:Fin a) (y:Fin b) :
    let z:=texActualR6RangeExtraIndexMaterial W i loc
    texActualR6LateCodeThreeRangeOneDirectMaterial W hk C rest z x y=rest z x y := by
  intro z
  have locVal : z.val=texActualR6CoreOffsetMaterial W i.val+loc.val := rfl
  have outside : z.val<texActualR6CoreOffsetMaterial W 1 ∨
      texActualR6CoreOffsetMaterial W 1+texActualR6CoreRangeWidthMaterial W 1≤z.val := by
    by_cases left:i.val<1
    · left
      have separated:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) i.val 1 left
      change texActualR6CoreOffsetMaterial W i.val+texActualR6CoreRangeWidthMaterial W i.val≤texActualR6CoreOffsetMaterial W 1 at separated
      have cap:=loc.isLt
      omega
    · right
      have right:1<i.val := by omega
      have separated:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 1 i.val right
      change texActualR6CoreOffsetMaterial W 1+texActualR6CoreRangeWidthMaterial W 1≤texActualR6CoreOffsetMaterial W i.val at separated
      omega
  apply texActualR6LateCodeThreeOutsideMaterial W hk C rest z x y
  rcases outside with left|right
  · exact Or.inl left
  · have room:=texActualR6LateCodeThreeWriterRoomMaterial W
    exact Or.inr (by omega)

end TwoTapes.Physical.Preparation
