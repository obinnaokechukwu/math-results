module
public import WindowTexActualR6FirstResetDirectMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One actual row of the R6 code1 reset, after selecting the literal
direct overlay. Startup and dispatcher override modes are disjoint.
The physical row and producing successor are computed, not assumed. -/
theorem texActualR6CoreFirstResetExactRowMaterial {q a p b r : Nat}
    (W : TexActualR6CoreWidthsMaterial) (gr : 0<r)
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (old : Table q a (r*TexActualR6DecoderRawBMaterial p b))
    (full : Table W.startupModes a (r*TexActualR6DecoderRawBMaterial p b))
    (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 a (r*TexActualR6DecoderRawBMaterial p b))
    (H : Table 3 a (r*TexActualR6DecoderRawBMaterial p b))
    (B : Table (2+(4*(W.blocks+2)+16)+3) a (r*TexActualR6DecoderRawBMaterial p b))
    (ingressEntry : Fin (texActualR6CoreRangeWidthMaterial W 14))
    (put : Fin a→Bool→Bool→Fin a) (loB hiB : Fin (r*TexActualR6DecoderRawBMaterial p b)→Bool)
    (lowA : Fin a→Bool) (next : Fin (texActualR6CoreRangeWidthMaterial W 6))
    (rest suffix : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin (r*TexActualR6DecoderRawBMaterial p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) a (r*TexActualR6DecoderRawBMaterial p b))
    (movingEntry : Fin W.movingCopy)
    (i : Fin ((3+(W.slotFactor+1))+7)) (x : Fin a) (y : Fin (r*TexActualR6DecoderRawBMaterial p b)) :
    let repaintStart:=texActualR6FirstResetEmbedIndexMaterial W 0
    let direct:=texActualR6FirstResetDirectMaterial W put loB hiB lowA next rest
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry
      direct suffix repaintStart movingEntry
    let row:=texActualFirstReturnResetBankMaterial W.slotFactor put loB hiB lowA i x y
    core (texActualR6FirstResetModeMaterial q W i) x y=
      ⟨texActualR6FirstResetOutputMaterial q W next row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro repaintStart direct core row
  let loc:=texActualR6FirstResetEmbedIndexMaterial W i
  let off:=texActualR6CoreOffsetMaterial W 5
  let z : Fin (texActualR6CoreExtraMaterial W):=⟨off+i.val,by
    have room:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 5 23 (by decide)
    change off+(3+(W.slotFactor+11)+3)≤texActualR6CoreExtraMaterial W at room
    have bound:=i.isLt
    omega⟩
  have same : texActualR6CoreModeMaterial q W 5 loc=phaseSpliceNewMode q z := by
    apply Fin.ext
    rw [texActualR6CoreModeValMaterial]
    change q+off+i.val=q+(off+i.val)
    omega
  have physical:=texActualR6CoreDispatchedPhysicalRowMaterial W gr hd hr old full allocatorStop oldA H B
    ingressEntry direct suffix repaintStart movingEntry 5 (by decide) loc x y
  change core (texActualR6FirstResetModeMaterial q W i) x y=
    texActualR6CoreBodyMaterial W old full allocatorStop oldA H B ingressEntry direct suffix
      (texActualR6CoreModeMaterial q W 5 loc) x y at physical
  rw [physical,same]
  let nextMode:=texActualR6CoreModeMaterial q W 14 ingressEntry
  let D:=texActualR6StartupBankMaterial W full allocatorStop oldA H B nextMode
  let fallback (v : Fin (texActualR6CoreExtraMaterial W)) (xa : Fin a) (yb : Fin (r*TexActualR6DecoderRawBMaterial p b)):=
    if v.val<texActualR6CoreOffsetMaterial W 8 then direct v xa yb else suffix v xa yb
  change texActualStaticContinuationMaterial old (texActualEpochStaticBankListFutureMaterial [D] fallback)
    (phaseSpliceNewMode q z) x y=_
  rw [texActualStaticContinuationNewRowMaterial]
  change texActualEpochStaticBankFutureMaterial D fallback z x y=_
  have startRoom:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 1 5 (by decide)
  change texActualR6CoreOffsetMaterial W 1+texActualR6CoreRangeWidthMaterial W 1≤off at startRoom
  rw [(texActualR6CoreDirectOffsetEquationsMaterial W).1] at startRoom
  have outside : ¬(D.offset≤z.val ∧ z.val<D.offset+D.size) := by
    change ¬(0≤texActualR6CoreOffsetMaterial W 5+i.val ∧
      texActualR6CoreOffsetMaterial W 5+i.val<0+texActualR6CoreRangeWidthMaterial W 0)
    omega
  unfold texActualEpochStaticBankFutureMaterial
  rw [dite_eq_right outside]
  have directRoom:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 5 8 (by decide)
  change off+(3+(W.slotFactor+11)+3)≤texActualR6CoreOffsetMaterial W 8 at directRoom
  have yesDirect : z.val<texActualR6CoreOffsetMaterial W 8 := by
    have lt:=i.isLt
    change off+i.val<texActualR6CoreOffsetMaterial W 8
    omega
  unfold fallback
  rw [ite_eq_left yesDirect]
  exact texActualR6FirstResetDirectExactRowMaterial W put loB hiB lowA next rest i x y

end TwoTapes.Physical.Preparation
