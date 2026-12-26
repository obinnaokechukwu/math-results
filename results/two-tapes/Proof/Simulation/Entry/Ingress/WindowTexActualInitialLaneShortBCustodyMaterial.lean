module
public import WindowTexActualFirstReflectShortBChartMaterial
public import WindowTexActualSelectedTrailingAndInitialWindowGuideCustodyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Carry the actual reflected physical short ruler into the next
selected lane. The four middle physical writers retain the complete
inner B word; the trailing writer is confined to D and the actual
W strip, disjoint from the enlarged deposit ruler. The final bank
echoes B. This is the exact field transport needed by the next real
lane, not an inference of a ruler from its state or address. -/
theorem texActualInitialLaneShortBCustodyMaterial {p b r : Nat}
    (hg : 0<r) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (reflected cleaned signed high cleared trailing final : Int→Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (Dp W B0 trailingAt : Int) (L m : Nat)
    (station : trailingAt≤Dp+Int.ofNat (4*L)) (beforeW : Dp+Int.ofNat (4*L)<W)
    (gap : W+Int.ofNat (6*m)<B0)
    (chart : ∀ i<m,let w:=texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (reflected (B0+Int.ofNat (m-1-i)))
      rulerHighBit w=decide (i=0) ∧ rulerLowBit w=decide (i+1=m))
    (cleanRaw : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (cleaned z)=stationarySlotOld (texEpochRecordGuidePos hg) (reflected z))
    (signRaw : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (signed z)=stationarySlotOld (texEpochRecordGuidePos hg) (cleaned z))
    (highRaw : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (high z)=stationarySlotOld (texEpochRecordGuidePos hg) (signed z))
    (clearRaw : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (cleared z)=stationarySlotOld (texEpochRecordGuidePos hg) (high z))
    (trailExterior : ∀ z,z≠trailingAt → (∀ i≤6*m,z≠W+Int.ofNat i) → trailing z=cleared z)
    (backEcho : final=trailing) :
    ∀ i<m,let w:=texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (final (B0+Int.ofNat (m-1-i)))
      rulerHighBit w=decide (i=0) ∧ rulerLowBit w=decide (i+1=m) := by
  intro i hi
  let z:=B0+Int.ofNat (m-1-i)
  have zGe : B0≤z := Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
  have wGe : W≤W+Int.ofNat (6*m) := Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
  have trailNe : z≠trailingAt := ne_of_gt (station.trans_lt ((beforeW.trans_le wGe).trans (gap.trans_le zGe)))
  have stripNe (j : Nat) (hj : j≤6*m) : z≠W+Int.ofNat j :=
    ne_of_gt ((Int.add_le_add_left (Int.ofNat_le.mpr hj) W).trans_lt (gap.trans_le zGe))
  have raw : stationarySlotOld (texEpochRecordGuidePos hg) (final z)=stationarySlotOld (texEpochRecordGuidePos hg) (reflected z) := by
    rw [backEcho,trailExterior z trailNe stripNe,clearRaw,highRaw,signRaw,cleanRaw]
  have read : texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (final z)=
      texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (reflected z) := by
    unfold texActualFirstReflectShortBReadMaterial
    rw [raw]
  change rulerHighBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (final z))=decide (i=0) ∧
    rulerLowBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (final z))=decide (i+1=m)
  rw [read]
  exact chart i hi

end TwoTapes.Physical.Preparation
