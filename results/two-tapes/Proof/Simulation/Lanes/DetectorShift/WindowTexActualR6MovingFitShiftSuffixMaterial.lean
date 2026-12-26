module
public import WindowTexActualR6MovingFitShiftModeMaterial
public import WindowTexActualDetectorSelectedShortObserverFactors

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual current detector bank on the selected common physical
carrier. The equality of the donor A carrier is the verified literal
selected-allocator shape; no reconstructed historical table is used. -/
def texActualR6MovingFitBankMaterial {p a b k g r : Nat} (hk : 0<k)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (low high : Fin (TexActualSuccessShiftA p a)→Bool) :
    Table (texActualDetectorAllFitCount k) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  texActualDetectorAllFitTable (hRaw:=TexActualDetectorDeepRawA a) hk hp hd hh hr hg D E low high

/-- Actual fixed range 11 fit and 12 shift row overlays, with the
literal historical producing exits. The tail includes the actual
range13 post rows and later ingress banks, not an assumed execution. -/
def texActualR6MovingFitShiftSuffixMaterial {q p a b k g r : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (shiftWidth : texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1))
    (hk : 0<k) (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (low high slotLow : Fin (TexActualSuccessShiftA p a)→Bool)
    (parentRight highB lowB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→
      Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a)
        (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) :=
  let fit:=texActualR6MovingFitBankMaterial hk hp hd hh hr hg D E low high
  let shift:=texOriginalActualAllSuccessfulShiftTable hk hp hd hh hr hg D E slotLow high parentRight highB lowB
  let later:=texActualR6RangeSuffixRowsMaterial W 12 shiftWidth shift
    (texActualR6MovingShiftOutputMaterial q W shiftWidth postWidth) rest
  texActualR6RangeSuffixRowsMaterial W 11 fitWidth fit
    (texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth) later

theorem texActualR6MovingFitSuffixExactRowMaterial {q p a b k g r : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (shiftWidth : texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1))
    (hk : 0<k) (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (low high slotLow : Fin (TexActualSuccessShiftA p a)→Bool)
    (parentRight highB lowB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→
      Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a)
        (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (i : Fin (texActualDetectorAllFitCount k)) (x : Fin (TexActualSuccessShiftA p a))
    (y : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) :
    let z:=texActualR6RangeExtraIndexMaterial W 11 (Fin.cast fitWidth.symm i)
    let row:=texActualR6MovingFitBankMaterial hk hp hd hh hr hg D E low high i x y
    texActualR6MovingFitShiftSuffixMaterial W fitWidth shiftWidth postWidth hk hp hd hh hr hg D E
      low high slotLow parentRight highB lowB rest z x y=
      ⟨texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth row.state,
        row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro z row
  exact texActualR6RangeSuffixExactRowMaterial W 11 fitWidth _ _ _ i x y

theorem texActualR6MovingShiftSuffixExactRowMaterial {q p a b k g r : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (shiftWidth : texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1))
    (hk : 0<k) (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (low high slotLow : Fin (TexActualSuccessShiftA p a)→Bool)
    (parentRight highB lowB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→
      Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a)
        (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (i : Fin (texOriginalActualAllSuccessfulShiftCount k)) (x : Fin (TexActualSuccessShiftA p a))
    (y : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) :
    let z:=texActualR6RangeExtraIndexMaterial W 12 (Fin.cast shiftWidth.symm i)
    let row:=texOriginalActualAllSuccessfulShiftTable hk hp hd hh hr hg D E slotLow high parentRight highB lowB i x y
    texActualR6MovingFitShiftSuffixMaterial W fitWidth shiftWidth postWidth hk hp hd hh hr hg D E
      low high slotLow parentRight highB lowB rest z x y=
      ⟨texActualR6MovingShiftOutputMaterial q W shiftWidth postWidth row.state,
        row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro z row
  have room:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 11 12 (by decide)
  change texActualR6CoreOffsetMaterial W 11+texActualR6CoreRangeWidthMaterial W 11≤texActualR6CoreOffsetMaterial W 12 at room
  have zv : z.val=texActualR6CoreOffsetMaterial W 12+i.val := rfl
  have away : z.val<texActualR6CoreOffsetMaterial W 11 ∨
      texActualR6CoreOffsetMaterial W 11+texActualR6CoreRangeWidthMaterial W 11≤z.val :=
    Or.inr (by rw [zv]; omega)
  unfold texActualR6MovingFitShiftSuffixMaterial
  rw [texActualR6RangeSuffixOutsideMaterial W 11 fitWidth _ _ _ z away x y]
  exact texActualR6RangeSuffixExactRowMaterial W 12 shiftWidth _ _ _ i x y

end TwoTapes.Physical.Preparation
