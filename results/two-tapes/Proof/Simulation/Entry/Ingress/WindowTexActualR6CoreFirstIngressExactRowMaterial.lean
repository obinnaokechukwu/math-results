module
public import WindowTexActualR6FirstIngressSuffixMaterial
public import WindowTexActualR6CoreDispatchedRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The real first-stage local entry is mode zero of the actual fixed
four-bank C. The width equality simply identifies the static range. -/
def texActualR6FirstIngressEntryMaterial (W : TexActualR6CoreWidthsMaterial)
    {k : Nat} (width : texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k) :
    Fin (texActualR6CoreRangeWidthMaterial W 14) :=
  Fin.cast width.symm ⟨0,by unfold texActualR6FirstDirectIngressModeCountMaterial texActualR6FirstDirectStageModeCountMaterial; omega⟩

/-- Range 14 is genuinely selected by the real R6 core. Its literal
suffix overlay follows after the startup bank and all direct ranges.
The actual caller/prepared overrides are disjoint, so one core row
is the actual C row and its actual producing successor retag.
No row equality is supplied as a premise. -/
theorem texActualR6CoreFirstIngressExactRowMaterial {q a p b r k : Nat}
    (W : TexActualR6CoreWidthsMaterial) (gr : 0<r)
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (old : Table q (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (full : Table W.startupModes (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (H : Table 3 (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (B : Table (2+(4*(W.blocks+2)+16)+3) (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (width : texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k)
    (C : TexActualR6FirstDirectFixedBanksMaterial k (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (direct rest : Fin (texActualR6CoreExtraMaterial W)→Fin (2*a)→Fin (r*TexActualR6DecoderRawBMaterial p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
    (i : Fin (texActualR6FirstDirectIngressModeCountMaterial k)) (x : Fin (2*a)) (y : Fin (r*TexActualR6DecoderRawBMaterial p b)) :
    let entry:=texActualR6FirstIngressEntryMaterial W width
    let suffix:=texActualR6FirstIngressSuffixMaterial W width C rest
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B entry direct suffix repaintStart movingEntry
    let row:=texActualR6FirstDirectFixedIngressTableMaterial C i x y
    core (texActualR6FirstIngressLocalModeMaterial q W width i) x y=
      ⟨texActualR6FirstIngressOutputModeMaterial q W width row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro entry suffix core row
  let loc : Fin (texActualR6CoreRangeWidthMaterial W 14):=Fin.cast width.symm i
  let off:=texActualR6CoreOffsetMaterial W 14
  let z : Fin (texActualR6CoreExtraMaterial W):=⟨off+i.val,by
    have room:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 14 23 (by decide)
    change off+texActualR6CoreRangeWidthMaterial W 14≤texActualR6CoreExtraMaterial W at room
    rw [width] at room
    have lt:=i.isLt
    omega⟩
  have zv : z.val=off+i.val := rfl
  have lv : loc.val=i.val := rfl
  have same : texActualR6CoreModeMaterial q W 14 loc=phaseSpliceNewMode q z := by
    apply Fin.ext
    rw [texActualR6CoreModeValMaterial]
    change q+off+loc.val=q+z.val
    rw [lv,zv]
    omega
  have physical:=texActualR6CoreDispatchedPhysicalRowMaterial W gr hd hr old full allocatorStop oldA H B
    entry direct suffix repaintStart movingEntry 14 (by decide) loc x y
  change core (texActualR6FirstIngressLocalModeMaterial q W width i) x y=
    texActualR6CoreBodyMaterial W old full allocatorStop oldA H B entry direct suffix
      (texActualR6CoreModeMaterial q W 14 loc) x y at physical
  rw [physical,same]
  let next:=texActualR6CoreModeMaterial q W 14 entry
  let D:=texActualR6StartupBankMaterial W full allocatorStop oldA H B next
  let fallback (v : Fin (texActualR6CoreExtraMaterial W)) (xa : Fin (2*a)) (yb : Fin (r*TexActualR6DecoderRawBMaterial p b)):=
    if v.val<texActualR6CoreOffsetMaterial W 8 then direct v xa yb else suffix v xa yb
  change texActualStaticContinuationMaterial old (texActualEpochStaticBankListFutureMaterial [D] fallback)
    (phaseSpliceNewMode q z) x y=_
  rw [texActualStaticContinuationNewRowMaterial]
  change texActualEpochStaticBankFutureMaterial D fallback z x y=_
  have startRoom:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 1 14 (by decide)
  change texActualR6CoreOffsetMaterial W 1+texActualR6CoreRangeWidthMaterial W 1≤off at startRoom
  rw [(texActualR6CoreDirectOffsetEquationsMaterial W).1] at startRoom
  have outside : ¬(D.offset≤z.val ∧ z.val<D.offset+D.size) := by
    change ¬(0≤z.val ∧ z.val<0+texActualR6CoreRangeWidthMaterial W 0)
    omega
  unfold texActualEpochStaticBankFutureMaterial
  rw [dite_eq_right outside]
  have directRoom:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 8 14 (by decide)
  change texActualR6CoreOffsetMaterial W 8+texActualR6CoreRangeWidthMaterial W 8≤off at directRoom
  have notDirect : ¬z.val<texActualR6CoreOffsetMaterial W 8 := by omega
  unfold fallback
  rw [ite_eq_right notDirect]
  exact texActualR6FirstIngressSuffixExactRowMaterial W width C rest i x y

end TwoTapes.Physical.Preparation
