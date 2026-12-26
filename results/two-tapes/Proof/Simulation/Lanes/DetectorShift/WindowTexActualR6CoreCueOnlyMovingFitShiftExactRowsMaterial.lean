module
public import WindowTexActualR6MovingFitShiftSuffixMaterial
public import WindowTexActualR6CoreFirstIngressExactRowMaterial
public import WindowTexActualR6CueOnlyRangeEightOutsideLaterMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- A genuine physical suffix row of the dispatched R6 core is its
fixed suffix instruction. The startup and all direct overrides are
outside this range, as are the actual three dispatch controls. -/
theorem texActualR6CoreSuffixPhysicalExactRowMaterial {q a p b r : Nat}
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
    (i : Fin 23) (lowSide : 8≤i.val) (physical : i.val<18)
    (idx : Fin (texActualR6CoreRangeWidthMaterial W i.val)) (x : Fin a) (y : Fin (r*TexActualR6DecoderRawBMaterial p b)) :
    texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
      (texActualR6CoreModeMaterial q W i idx) x y=
      suffix (texActualR6RangeExtraIndexMaterial W i idx) x y := by
  let z:=texActualR6RangeExtraIndexMaterial W i idx
  have zv : z.val=texActualR6CoreOffsetMaterial W i.val+idx.val := rfl
  have row:=texActualR6CoreDispatchedPhysicalRowMaterial W gr hd hr old full allocatorStop oldA H B
    ingressEntry direct suffix repaintStart movingEntry i physical idx x y
  rw [row,←texActualR6RangeExtraModeMaterial q W i idx]
  let next:=texActualR6CoreModeMaterial q W 14 ingressEntry
  let D:=texActualR6StartupBankMaterial W full allocatorStop oldA H B next
  let fallback (v : Fin (texActualR6CoreExtraMaterial W)) (xa : Fin a) (yb : Fin (r*TexActualR6DecoderRawBMaterial p b)) :=
    if v.val<texActualR6CoreOffsetMaterial W 8 then direct v xa yb else suffix v xa yb
  change texActualStaticContinuationMaterial old (texActualEpochStaticBankListFutureMaterial [D] fallback)
    (phaseSpliceNewMode q z) x y=suffix z x y
  rw [texActualStaticContinuationNewRowMaterial]
  change texActualEpochStaticBankFutureMaterial D fallback z x y=suffix z x y
  have startRoom:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 0 i.val (by omega)
  change texActualR6CoreOffsetMaterial W 0+texActualR6CoreRangeWidthMaterial W 0≤texActualR6CoreOffsetMaterial W i.val at startRoom
  have outside : ¬(D.offset≤z.val ∧ z.val<D.offset+D.size) := by
    change ¬(0≤z.val ∧ z.val<0+texActualR6CoreRangeWidthMaterial W 0)
    have off0 : texActualR6CoreOffsetMaterial W 0=0 := rfl
    rw [off0] at startRoom
    omega
  unfold texActualEpochStaticBankFutureMaterial
  rw [dite_eq_right outside]
  have directRoom : texActualR6CoreOffsetMaterial W 8≤texActualR6CoreOffsetMaterial W i.val := by
    by_cases same : i.val=8
    · rw [same]
    · have room:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 8 i.val (by omega)
      change texActualR6CoreOffsetMaterial W 8+texActualR6CoreRangeWidthMaterial W 8≤texActualR6CoreOffsetMaterial W i.val at room
      omega
  have notDirect : ¬z.val<texActualR6CoreOffsetMaterial W 8 := by omega
  unfold fallback
  rw [ite_eq_right notDirect]

/-- Both actual measured banks in ranges 11 and 12 of the same
dispatched core that still has its actual first-ingress range 14.
The row formulas are proved from the concrete suffix construction,
not supplied as a premise. The range13 post rows remain the
same fixed rest, so this does not claim their physical completion. -/
theorem texActualR6CoreCueOnlyMovingFitShiftExactRowsMaterial {q p a b k g r n8 : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (shiftWidth : texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1))
    (ingressWidth : texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k)
    (np8:0<n8) (room8:n8≤W.epochAllLaneModes)
    (bank8:Table n8 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (hOrder:13≤W.epochAllLaneModes) (order:Table 13 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (hk : 0<k) (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (low high slotLow : Fin (TexActualSuccessShiftA p a)→Bool)
    (parentRight highB lowB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (old : Table q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (full : Table W.startupModes (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (H : Table 3 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (B : Table (2+(4*(W.blocks+2)+16)+3) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (C : TexActualR6FirstDirectFixedBanksMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (direct rest : Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy) :
    let entry:=texActualR6FirstIngressEntryMaterial W ingressWidth
    let fitShift:=texActualR6MovingFitShiftSuffixMaterial W fitWidth shiftWidth postWidth hk hp hd hh hr hg D E
      low high slotLow parentRight highB lowB rest
    let fallback:=texActualR6AllLanePhysicalRestMaterial W np8 room8 bank8 fitShift
    let orderRest:=texActualR6FirstOrderPrefixSuffixMaterial W hOrder order fallback
    let suffix:=texActualR6FirstIngressSuffixMaterial W ingressWidth C orderRest
    let core:=texActualR6CoreDispatchedRowsMaterial W (texEpochRecordGuidePos hg) hd hr old full allocatorStop oldA H B
      entry direct suffix repaintStart movingEntry
    (∀ i x y,let row:=texActualR6MovingFitBankMaterial hk hp hd hh hr hg D E low high i x y
      core (texActualR6MovingFitModeMaterial q W fitWidth i) x y=
        ⟨texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth row.state,
          row.writeA,row.writeB,row.moveA,row.moveB⟩) ∧
    (∀ i x y,let row:=texOriginalActualAllSuccessfulShiftTable hk hp hd hh hr hg D E slotLow high parentRight highB lowB i x y
      core (texActualR6MovingShiftModeMaterial q W shiftWidth i) x y=
        ⟨texActualR6MovingShiftOutputMaterial q W shiftWidth postWidth row.state,
          row.writeA,row.writeB,row.moveA,row.moveB⟩) := by
  intro entry fitShift fallback orderRest suffix core
  constructor
  · intro i x y row
    let loc:=Fin.cast fitWidth.symm i
    let z:=texActualR6RangeExtraIndexMaterial W 11 loc
    have actual:=texActualR6CoreSuffixPhysicalExactRowMaterial W (texEpochRecordGuidePos hg) hd hr old full allocatorStop oldA H B
      entry direct suffix repaintStart movingEntry 11 (by decide) (by decide) loc x y
    change core (texActualR6MovingFitModeMaterial q W fitWidth i) x y=suffix z x y at actual
    rw [actual]
    have room:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 11 14 (by decide)
    change texActualR6CoreOffsetMaterial W 11+texActualR6CoreRangeWidthMaterial W 11≤texActualR6CoreOffsetMaterial W 14 at room
    have zv : z.val=texActualR6CoreOffsetMaterial W 11+i.val := rfl
    have outside : z.val<texActualR6CoreOffsetMaterial W 14 := by
      rw [fitWidth] at room
      rw [zv]
      have lt:=i.isLt
      omega
    change texActualR6FirstIngressSuffixMaterial W ingressWidth C orderRest z x y=_
    rw [texActualR6FirstIngressSuffixOutsideMaterial W ingressWidth C orderRest z (Or.inl outside) x y]
    have sep8:=texActualR6CueOnlyRangeEightOutsideLaterMaterial W np8 room8 bank8 hOrder order fitShift 11 (by decide) loc x y
    change orderRest z x y=fitShift z x y at sep8
    rw [sep8]
    exact texActualR6MovingFitSuffixExactRowMaterial W fitWidth shiftWidth postWidth hk hp hd hh hr hg D E
      low high slotLow parentRight highB lowB rest i x y
  · intro i x y row
    let loc:=Fin.cast shiftWidth.symm i
    let z:=texActualR6RangeExtraIndexMaterial W 12 loc
    have actual:=texActualR6CoreSuffixPhysicalExactRowMaterial W (texEpochRecordGuidePos hg) hd hr old full allocatorStop oldA H B
      entry direct suffix repaintStart movingEntry 12 (by decide) (by decide) loc x y
    change core (texActualR6MovingShiftModeMaterial q W shiftWidth i) x y=suffix z x y at actual
    rw [actual]
    have room:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 12 14 (by decide)
    change texActualR6CoreOffsetMaterial W 12+texActualR6CoreRangeWidthMaterial W 12≤texActualR6CoreOffsetMaterial W 14 at room
    have zv : z.val=texActualR6CoreOffsetMaterial W 12+i.val := rfl
    have outside : z.val<texActualR6CoreOffsetMaterial W 14 := by
      rw [shiftWidth] at room
      rw [zv]
      have lt:=i.isLt
      omega
    change texActualR6FirstIngressSuffixMaterial W ingressWidth C orderRest z x y=_
    rw [texActualR6FirstIngressSuffixOutsideMaterial W ingressWidth C orderRest z (Or.inl outside) x y]
    have sep8:=texActualR6CueOnlyRangeEightOutsideLaterMaterial W np8 room8 bank8 hOrder order fitShift 12 (by decide) loc x y
    change orderRest z x y=fitShift z x y at sep8
    rw [sep8]
    exact texActualR6MovingShiftSuffixExactRowMaterial W fitWidth shiftWidth postWidth hk hp hd hh hr hg D E
      low high slotLow parentRight highB lowB rest i x y

end TwoTapes.Physical.Preparation
