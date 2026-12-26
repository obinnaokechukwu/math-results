module
public import WindowTexActualR6MovingPostSuffixOutsideMaterial
public import WindowTexActualR6MovingPostRangeThroughFitIngressMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact static interval exclusion of any different existing bank.
No runtime state, clock or geometry is needed. -/
theorem texActualR6RangeExtraOutsideOtherMaterial
    (W:TexActualR6CoreWidthsMaterial) (i:Fin 23) (j:Nat) (different:i.val≠j)
    (loc:Fin (texActualR6CoreRangeWidthMaterial W i.val)) :
    let z:=texActualR6RangeExtraIndexMaterial W i loc
    z.val<texActualR6CoreOffsetMaterial W j∨texActualR6CoreOffsetMaterial W j+texActualR6CoreRangeWidthMaterial W j≤z.val := by
  intro z
  have val:z.val=texActualR6CoreOffsetMaterial W i.val+loc.val:=rfl
  have inside:=loc.isLt
  rcases Nat.lt_trichotomy i.val j with lt|eq|gt
  · left
    have sep:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) i.val j lt
    change texActualR6CoreOffsetMaterial W i.val+texActualR6CoreRangeWidthMaterial W i.val≤texActualR6CoreOffsetMaterial W j at sep
    omega
  · exact False.elim (different eq)
  · right
    have sep:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) j i.val gt
    change texActualR6CoreOffsetMaterial W j+texActualR6CoreRangeWidthMaterial W j≤texActualR6CoreOffsetMaterial W i.val at sep
    omega

/-- The installed original range9/16 physical rows survive the
already fixed actual outer first-ingress, fit, shift and post banks. -/
theorem texActualR6MovingPrefixThroughLaterSuffixMaterial {q p a b k g r : Nat}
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
    (post : TexActualR6MovingPostBanksMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (i:Fin 23) (range:i=(9:Fin 23)∨i=(16:Fin 23))
    (idx:Fin (texActualR6CoreRangeWidthMaterial W i.val))
    (x:Fin (TexActualSuccessShiftA p a)) (y:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) :
    let z:=texActualR6RangeExtraIndexMaterial W i idx
    let postRest:=texActualR6MovingPostSuffixMaterial W postWidth post rest
    let F:=texActualR6MovingFitShiftSuffixMaterial W fitWidth shiftWidth postWidth hk hp hd hh hr hg D E
      low high slotLow parentRight highB lowB postRest
    texActualR6FirstIngressSuffixMaterial W ingressWidth C F z x y=rest z x y := by
  intro z postRest F
  have different(j:Nat)(h9:j≠9)(h16:j≠16):i.val≠j:=by
    intro eq
    rcases range with rfl|rfl
    · exact h9 eq.symm
    · exact h16 eq.symm
  have out14:=texActualR6RangeExtraOutsideOtherMaterial W i 14 (different 14 (by decide) (by decide)) idx
  have out11:=texActualR6RangeExtraOutsideOtherMaterial W i 11 (different 11 (by decide) (by decide)) idx
  have out12:=texActualR6RangeExtraOutsideOtherMaterial W i 12 (different 12 (by decide) (by decide)) idx
  have out13:=texActualR6RangeExtraOutsideOtherMaterial W i 13 (different 13 (by decide) (by decide)) idx
  rw [texActualR6FirstIngressSuffixOutsideMaterial W ingressWidth C F z out14 x y]
  unfold F texActualR6MovingFitShiftSuffixMaterial
  rw [texActualR6RangeSuffixOutsideMaterial W 11 fitWidth _ _ _ z out11 x y]
  rw [texActualR6RangeSuffixOutsideMaterial W 12 shiftWidth _ _ _ z out12 x y]
  exact texActualR6MovingPostSuffixOutsideMaterial W postWidth post rest z x y out13

end TwoTapes.Physical.Preparation
