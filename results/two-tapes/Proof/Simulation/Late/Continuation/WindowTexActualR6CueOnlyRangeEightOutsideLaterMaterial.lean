module
public import WindowTexActualR6AllLanePhysicalRestMaterial
public import WindowTexActualR6FirstOrderPrefixMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The distinct chosen all-lane range8 and actual ordinary first
comparator overlay do not change any later physical range row.
This is a precise row identity at i>8, not whole-P identity. -/
theorem texActualR6CueOnlyRangeEightOutsideLaterMaterial {q a b n8 : Nat}
    (W : TexActualR6CoreWidthsMaterial) (np8 : 0<n8) (room8 : n8≤W.epochAllLaneModes)
    (bank8 : Table n8 a b) (hOrder : 13≤W.epochAllLaneModes) (order : Table 13 a b)
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i : Fin 23) (after : 8<i.val) (loc : Fin (texActualR6CoreRangeWidthMaterial W i.val)) (x : Fin a) (y : Fin b) :
    let fallback:=texActualR6AllLanePhysicalRestMaterial W np8 room8 bank8 rest
    let mounted:=texActualR6FirstOrderPrefixSuffixMaterial W hOrder order fallback
    let z:=texActualR6RangeExtraIndexMaterial W i loc
    mounted z x y=rest z x y :=by
  intro fallback mounted z
  have sep8:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 8 i.val after
  change texActualR6CoreOffsetMaterial W 8+W.epochAllLaneModes≤texActualR6CoreOffsetMaterial W i.val at sep8
  have zv : z.val=texActualR6CoreOffsetMaterial W i.val+loc.val:=rfl
  have above : texActualR6CoreOffsetMaterial W 8+W.epochAllLaneModes≤z.val:=by
    rw [zv]
    exact sep8.trans (Nat.le_add_right _ _)
  have aboveOrder:texActualR6CoreOffsetMaterial W 8+13≤z.val:=(Nat.add_le_add_left hOrder _).trans above
  have aboveBank:texActualR6CoreOffsetMaterial W 8+n8≤z.val:=(Nat.add_le_add_left room8 _).trans above
  have orderOutside:mounted z x y=fallback z x y:=by
    unfold mounted texActualR6FirstOrderPrefixSuffixMaterial
    rw [dite_eq_right (fun h=>Nat.not_lt_of_ge aboveOrder h.2)]
  exact orderOutside.trans (texActualR6AllLanePhysicalRestOutsideMaterial W np8 room8 bank8 rest z x y (Or.inr aboveBank))

end TwoTapes.Physical.Preparation
