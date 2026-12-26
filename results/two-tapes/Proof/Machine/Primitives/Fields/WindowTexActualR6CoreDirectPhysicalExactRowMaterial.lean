module
public import WindowTexActualR6CoreDispatchedRowsMaterial
public import WindowTexActualR6MovingRangeSubMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Every actual physical direct range1–7 row delegates to that same
chosen direct continuation. Independent of particular direct table;
startup and five special dispatcher modes provably disjoint. -/
theorem texActualR6CoreDirectPhysicalExactRowMaterial {q a p b r : Nat}
    (W:TexActualR6CoreWidthsMaterial) (gr:0<r)
    (hd:0<2*(p*(UnitRulerB b))) (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (old:Table q a (r*TexActualR6DecoderRawBMaterial p b))
    (full:Table W.startupModes a (r*TexActualR6DecoderRawBMaterial p b))
    (allocatorStop:Fin W.startupModes)
    (oldA:Table 2 a (r*TexActualR6DecoderRawBMaterial p b))
    (H:Table 3 a (r*TexActualR6DecoderRawBMaterial p b))
    (B:Table (2+(4*(W.blocks+2)+16)+3) a (r*TexActualR6DecoderRawBMaterial p b))
    (entry:Fin (texActualR6CoreRangeWidthMaterial W 14))
    (direct suffix:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin (r*TexActualR6DecoderRawBMaterial p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) a (r*TexActualR6DecoderRawBMaterial p b))
    (repaintStart:Fin (3+(W.slotFactor+11)+3)) (movingEntry:Fin W.movingCopy)
    (i:Fin 23) (lower:0<i.val) (upper:i.val<8)
    (loc:Fin (texActualR6CoreRangeWidthMaterial W i.val)) (x:Fin a) (y:Fin (r*TexActualR6DecoderRawBMaterial p b)) :
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B entry direct suffix repaintStart movingEntry
    let z:=texActualR6RangeExtraIndexMaterial W i loc
    core (texActualR6CoreModeMaterial q W i loc) x y=direct z x y := by
  intro core z
  let off:=texActualR6CoreOffsetMaterial W i.val
  have zv:z.val=off+loc.val := rfl
  have same:texActualR6CoreModeMaterial q W i loc=phaseSpliceNewMode q z := by
    apply Fin.ext
    rw [texActualR6CoreModeValMaterial]
    change q+off+loc.val=q+z.val
    rw [zv]
    omega
  have physical:=texActualR6CoreDispatchedPhysicalRowMaterial W gr hd hr old full allocatorStop oldA H B
    entry direct suffix repaintStart movingEntry i (by omega) loc x y
  change core (texActualR6CoreModeMaterial q W i loc) x y=
    texActualR6CoreBodyMaterial W old full allocatorStop oldA H B entry direct suffix
      (texActualR6CoreModeMaterial q W i loc) x y at physical
  rw [physical,same]
  let next:=texActualR6CoreModeMaterial q W 14 entry
  let D:=texActualR6StartupBankMaterial W full allocatorStop oldA H B next
  let fallback (v:Fin (texActualR6CoreExtraMaterial W)) (xa:Fin a) (yb:Fin (r*TexActualR6DecoderRawBMaterial p b)):=
    if v.val<texActualR6CoreOffsetMaterial W 8 then direct v xa yb else suffix v xa yb
  change texActualStaticContinuationMaterial old (texActualEpochStaticBankListFutureMaterial [D] fallback)
    (phaseSpliceNewMode q z) x y=_
  rw [texActualStaticContinuationNewRowMaterial]
  change texActualEpochStaticBankFutureMaterial D fallback z x y=_
  have startRoom:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 0 i.val lower
  change 0+texActualR6CoreRangeWidthMaterial W 0≤off at startRoom
  have outside : ¬(D.offset≤z.val ∧ z.val<D.offset+D.size) := by
    change ¬(0≤z.val ∧ z.val<0+texActualR6CoreRangeWidthMaterial W 0)
    rw [zv]
    omega
  unfold texActualEpochStaticBankFutureMaterial
  rw [dite_eq_right outside]
  have directRoom:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) i.val 8 upper
  change off+texActualR6CoreRangeWidthMaterial W i.val≤texActualR6CoreOffsetMaterial W 8 at directRoom
  have yes:z.val<texActualR6CoreOffsetMaterial W 8 := by
    rw [zv]
    have cap:=loc.isLt
    omega
  unfold fallback
  rw [ite_eq_left yes]

end TwoTapes.Physical.Preparation
