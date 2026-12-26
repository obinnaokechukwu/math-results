module
public import WindowTexActualR6MovingRangeSubMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualR6FailedLateContinuationDirectMaterial
public import WindowTexActualR6LateCodeThreeOtherDirectRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- An exact installed local subbank cannot alter any row of a
different physical range of this same finite fixed controller. -/
theorem texActualR6MovingRangeSubOtherRangeMaterial {q a b n:Nat} (W:TexActualR6CoreWidthsMaterial)
    (j:Fin 23) (start:Nat) (room:start+n≤texActualR6CoreRangeWidthMaterial W j.val)
    (L:Table n a b) (exit:Fin n→Option (Fin (q+texActualR6CoreExtraMaterial W)))
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i:Fin 23) (away:i≠j) (loc:Fin (texActualR6CoreRangeWidthMaterial W i.val))
    (x:Fin a) (y:Fin b) :
    let z:=texActualR6RangeExtraIndexMaterial W i loc
    texActualR6MovingRangeSubSuffixMaterial W j start room L exit rest z x y=rest z x y := by
  intro z
  have value:z.val=texActualR6CoreOffsetMaterial W i.val+loc.val:=rfl
  have cap:=loc.isLt
  have outside:z.val<texActualR6CoreOffsetMaterial W j.val+start ∨
      texActualR6CoreOffsetMaterial W j.val+start+n≤z.val := by
    by_cases left:i.val<j.val
    · left
      have sep:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) i.val j.val left
      change texActualR6CoreOffsetMaterial W i.val+texActualR6CoreRangeWidthMaterial W i.val≤
        texActualR6CoreOffsetMaterial W j.val at sep
      omega
    · right
      have neq:i.val≠j.val:=fun eq=>away (Fin.ext eq)
      have right:j.val<i.val:=by omega
      have sep:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) j.val i.val right
      change texActualR6CoreOffsetMaterial W j.val+texActualR6CoreRangeWidthMaterial W j.val≤
        texActualR6CoreOffsetMaterial W i.val at sep
      omega
  exact texActualR6MovingRangeSubSuffixOutsideMaterial W j start room L exit rest z x y outside

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Complete chosen direct failure/late-return continuation with
code3 range1 body preserves all other ranges of the actual
underlying finite table, including the genuine range3 repaint,
range2 child entry and already mounted moving/initial banks. -/
theorem texActualR6FailedLateContinuationOtherRowsMaterial {q p a b ar:Nat} (W:TexActualR6CoreWidthsMaterial)
    (hk:0<W.lanes) (C:TexActualLateCodeThreeBanksMaterial W.lanes (TexActualSuccessShiftA p a) b)
    (hw:0<UnitRulerB (ConsumedPackedB a)) (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA:0<TexActualDetectorDeepRawA a) (hp:0<p)
    (F:TexSlotCounterLens b ar) (loB hiB guide:Fin b→Bool)
    (low homeA stop:Fin (TexActualSuccessShiftA p a)→Bool) (homeB:Fin ar→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin b→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) b)
    (i:Fin 23) (away1:i≠1) (away4:i≠4) (away7:i≠7)
    (loc:Fin (texActualR6CoreRangeWidthMaterial W i.val)) (x:Fin (TexActualSuccessShiftA p a)) (y:Fin b) :
    let z:=texActualR6RangeExtraIndexMaterial W i loc
    texActualR6LateCodeThreeRangeOneDirectMaterial W hk C
      (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) z x y=
      rest z x y := by
  intro z
  have sep1:i.val≠1:=fun h=>away1 (Fin.ext h)
  rw [texActualR6LateCodeThreeOtherDirectRowsMaterial W hk C
    (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) i sep1 loc x y]
  unfold texActualR6FailedLateContinuationDirectMaterial texActualR6FailedSuffixDirectMaterial
  rw [texActualR6MovingRangeSubOtherRangeMaterial W 7 0 (texActualR6FailedClearRoomMaterial W)
    (texActualFailedSuffixClearRewindTableMaterial F) (texActualR6FailedClearExitMaterial q W) _ i away7 loc x y]
  rw [texActualR6MovingRangeSubOtherRangeMaterial W 7 4 (texActualR6FailedScanRoomMaterial W)
    (texOriginalFailedSuffixBoundedFlagCountTable F guide low homeA stop homeB) (texActualR6FailedScanExitMaterial q W) _ i away7 loc x y]
  unfold texActualR6LateBranchDirectMaterial
  rw [texActualR6MovingRangeSubOtherRangeMaterial W 1 (50+(11*W.lanes+1)) (texActualR6LateBranchRoomMaterial W)
    (texOriginalFailedSuffixBoundedCountCycle F guide low homeA homeB) (texActualR6LateBranchExitMaterial q W) _ i away1 loc x y]
  unfold texActualR6LateNextShortDirectMaterial
  exact texActualR6MovingRangeSubOtherRangeMaterial W 4 0 (texActualR6LateNextShortRoomMaterial W)
    (texActualR6LateNextShortTableMaterial hw ha hA hp F loB hiB) (texActualR6LateNextShortExitMaterial q W) rest i away4 loc x y

end TwoTapes.Physical.Preparation
