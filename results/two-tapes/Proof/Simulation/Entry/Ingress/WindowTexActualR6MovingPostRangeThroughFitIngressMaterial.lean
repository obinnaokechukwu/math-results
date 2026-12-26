module
public import WindowTexActualR6CoreMovingFitShiftExactRowsMaterial
public import WindowTexActualR6MovingPostStaticBanksMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual range13 physical rows are not overwritten by range11/12
measured detector/shift or range14 first-direct ingress. This is the
same literal core suffix; it proves disjointness from static finite
widths, not an assumption about the physical state or clock. -/
theorem texActualR6MovingPostRangeThroughFitIngressMaterial {q p a b k g r : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (shiftWidth : texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1))
    (ingressWidth : texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k)
    (hk : 0<k) (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (low high slotLow : Fin (TexActualSuccessShiftA p a)→Bool)
    (parentRight highB lowB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (C : TexActualR6FirstDirectFixedBanksMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (postRest : Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (idx : Fin (texActualR6CoreRangeWidthMaterial W 13))
    (x : Fin (TexActualSuccessShiftA p a)) (y : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) :
    let z:=texActualR6RangeExtraIndexMaterial W 13 idx
    let F:=texActualR6MovingFitShiftSuffixMaterial W fitWidth shiftWidth postWidth hk hp hd hh hr hg D E
      low high slotLow parentRight highB lowB postRest
    texActualR6FirstIngressSuffixMaterial W ingressWidth C F z x y=postRest z x y := by
  intro z F
  have val : z.val=texActualR6CoreOffsetMaterial W 13+idx.val := rfl
  have earlier:=idx.isLt
  have sep14:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 13 14 (by decide)
  change texActualR6CoreOffsetMaterial W 13+texActualR6CoreRangeWidthMaterial W 13≤texActualR6CoreOffsetMaterial W 14 at sep14
  have outside14 : z.val<texActualR6CoreOffsetMaterial W 14 := by omega
  rw [texActualR6FirstIngressSuffixOutsideMaterial W ingressWidth C F z (Or.inl outside14) x y]
  have sep11:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 11 13 (by decide)
  change texActualR6CoreOffsetMaterial W 11+texActualR6CoreRangeWidthMaterial W 11≤texActualR6CoreOffsetMaterial W 13 at sep11
  have outside11 : texActualR6CoreOffsetMaterial W 11+texActualR6CoreRangeWidthMaterial W 11≤z.val := by omega
  have sep12:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 12 13 (by decide)
  change texActualR6CoreOffsetMaterial W 12+texActualR6CoreRangeWidthMaterial W 12≤texActualR6CoreOffsetMaterial W 13 at sep12
  have outside12 : texActualR6CoreOffsetMaterial W 12+texActualR6CoreRangeWidthMaterial W 12≤z.val := by omega
  unfold F texActualR6MovingFitShiftSuffixMaterial
  rw [texActualR6RangeSuffixOutsideMaterial W 11 fitWidth _ _ _ z (Or.inr outside11) x y]
  exact texActualR6RangeSuffixOutsideMaterial W 12 shiftWidth _ _ _ z (Or.inr outside12) x y

end TwoTapes.Physical.Preparation
