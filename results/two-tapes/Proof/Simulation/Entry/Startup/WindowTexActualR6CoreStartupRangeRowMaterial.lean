module
public import WindowTexActualR6CoreDispatchedRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Every instruction of the real R6 startup range is the exact
native V finite bank row, including its paid terminal dispatch.
The current dispatched core, not a hypothetical mounting, is
used. The singleton physical range is disjoint from the three
overridden caller/prepared controls, and its numeric embedding
agrees with the genuine static bank embedding. -/
theorem texActualR6CoreStartupRangeExactRowMaterial {q a p b r : Nat}
    (W : TexActualR6CoreWidthsMaterial) (gr : 0<r)
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (old : Table q a (r*TexActualR6DecoderRawBMaterial p b))
    (full : Table W.startupModes a (r*TexActualR6DecoderRawBMaterial p b))
    (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 a (r*TexActualR6DecoderRawBMaterial p b))
    (H : Table 3 a (r*TexActualR6DecoderRawBMaterial p b))
    (B : Table (2+(4*(W.blocks+2)+16)+3) a (r*TexActualR6DecoderRawBMaterial p b))
    (ingressEntry : Fin (texActualR6CoreRangeWidthMaterial W 14))
    (direct suffix : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin (r*TexActualR6DecoderRawBMaterial p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) a (r*TexActualR6DecoderRawBMaterial p b))
    (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
    (i : Fin (texActualR6CoreRangeWidthMaterial W 0)) (x : Fin a) (y : Fin (r*TexActualR6DecoderRawBMaterial p b)) :
    let next:=texActualR6CoreModeMaterial q W 14 ingressEntry
    let D:=texActualR6StartupBankMaterial W full allocatorStop oldA H B next
    texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
      (texActualR6CoreModeMaterial q W 0 i) x y=texActualEpochStaticBankRowMaterial D i x y := by
  intro next D
  let fallback (z : Fin (texActualR6CoreExtraMaterial W)) (x : Fin a) (y : Fin (r*TexActualR6DecoderRawBMaterial p b)) :=
    if z.val<texActualR6CoreOffsetMaterial W 8 then direct z x y else suffix z x y
  have separate : TexActualEpochBankRangesDisjointMaterial [D] := by
    simp [TexActualEpochBankRangesDisjointMaterial]
  let iD : Fin D.size:=i
  have native:=texActualEpochStaticBankGlobalExactRowMaterial old [D] fallback separate D (by simp) iD x y
  have mode : texActualR6CoreModeMaterial q W 0 i=texActualEpochStaticBankModeMaterial D iD := by
    apply Fin.ext
    calc
      (texActualR6CoreModeMaterial q W 0 i).val=q+texActualR6CoreOffsetMaterial W (0:Fin 23).val+i.val :=
        texActualR6CoreModeValMaterial q W 0 i
      _=q+D.offset+iD.val := rfl
      _=(texActualEpochStaticBankModeMaterial D iD).val := (texActualEpochStaticBankModeValMaterial D iD).symm
  have physical:=texActualR6CoreDispatchedPhysicalRowMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry
    direct suffix repaintStart movingEntry 0 (by decide) i x y
  rw [physical]
  unfold texActualR6CoreBodyMaterial
  rw [mode]
  exact native

end TwoTapes.Physical.Preparation
