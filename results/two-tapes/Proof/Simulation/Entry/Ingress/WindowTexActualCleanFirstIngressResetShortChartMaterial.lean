module
public import WindowTexActualFirstReturnSelectedBShortReadsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The genuine parent short ruler below Bc-1 survives the actual
clean stage (which retains every raw B word), the measured first
child deposit (whose exterior below Bc-1 is unchanged), and the
literal global mounting of that same child. The exact short
observer is the one used by the actual paid first reset. This
does not infer a short chart from I1 or a future returned child. -/
theorem texActualCleanFirstIngressResetShortChartMaterial {p b g : Nat}
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg : 0<g)
    (B0 Bc : Int) (m : Nat) (pose : Bc=B0+Int.ofNat (m+1))
    (inlet stage child actual : Int→Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (chart : ∀ i<m,let w:=stationarySlotOld (texEpochRecordGuidePos hg) (inlet (B0+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i+1=m))
    (stageRaw : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (stage z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (inlet z))
    (branchExterior : ∀ z,z<Bc-1 → child z=stage z)
    (mount : actual=child) :
    ∀ i<m,let bits:=texActualFirstReturnSelectedBShortBitsMaterial hb hp hB hd hr hg (actual (B0+Int.ofNat i))
      rulerLowBit bits=decide (i=0) ∧ rulerHighBit bits=decide (i+1=m) := by
  have right : Bc-1=B0+Int.ofNat m := by
    have sumCast : Int.ofNat (m+1)=Int.ofNat m+1 := (Int.ofNat_add_ofNat m 1).symm
    rw [pose,sumCast,←Int.add_assoc]
    exact Int.add_sub_cancel _ _
  intro i hi
  let z:=B0+Int.ofNat i
  have below : z<Bc-1 := by
    rw [right]
    exact Int.add_lt_add_left (Int.ofNat_lt.mpr hi) B0
  have actualWord : actual z=stage z := by
    rw [mount]
    exact branchExterior z below
  have bits : texActualFirstReturnSelectedBShortBitsMaterial hb hp hB hd hr hg (actual z)=
      unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) (inlet z))) := by
    unfold texActualFirstReturnSelectedBShortBitsMaterial texActualFirstReturnSelectedBShortWordMaterial
    rw [actualWord,stageRaw]
  change rulerLowBit (texActualFirstReturnSelectedBShortBitsMaterial hb hp hB hd hr hg (actual z))=decide (i=0) ∧
    rulerHighBit (texActualFirstReturnSelectedBShortBitsMaterial hb hp hB hd hr hg (actual z))=decide (i+1=m)
  rw [bits]
  exact chart i hi

end TwoTapes.Physical.Preparation
