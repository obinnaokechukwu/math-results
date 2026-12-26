module
public import WindowTexActualR6LateBranchDirectMaterial
public import WindowTexActualR6LateNextShortTableMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Single actual chosen direct continuation for the entire failed
suffix path: range7 clear/scan, range1 next/last decision, range4
short author. Overlays install disjoint literal physical rows into
the same finite direct continuation, no per-call program. -/
def texActualR6FailedLateContinuationDirectMaterial {q p a b ar:Nat} (W:TexActualR6CoreWidthsMaterial)
    (hw:0<UnitRulerB (ConsumedPackedB a)) (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA:0<TexActualDetectorDeepRawA a) (hp:0<p)
    (F:TexSlotCounterLens b ar) (loB hiB guide:Fin b→Bool)
    (low homeA stop:Fin (TexActualSuccessShiftA p a)→Bool) (homeB:Fin ar→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin b→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) b) :=
  let short:=texActualR6LateNextShortDirectMaterial W hw ha hA hp F loB hiB rest
  let branch:=texActualR6LateBranchDirectMaterial W F guide low homeA homeB short
  texActualR6FailedSuffixDirectMaterial W F guide low homeA stop homeB branch

theorem texActualR6FailedLateContinuationBranchRowMaterial {q p a b ar:Nat} (W:TexActualR6CoreWidthsMaterial)
    (hw:0<UnitRulerB (ConsumedPackedB a)) (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA:0<TexActualDetectorDeepRawA a) (hp:0<p)
    (F:TexSlotCounterLens b ar) (loB hiB guide:Fin b→Bool)
    (low homeA stop:Fin (TexActualSuccessShiftA p a)→Bool) (homeB:Fin ar→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin b→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) b)
    (i:Fin 19) (x:Fin (TexActualSuccessShiftA p a)) (y:Fin b) :
    let off:=50+(11*W.lanes+1)
    let loc:=texActualR6MovingRangeSubLocalMaterial W 1 off (texActualR6LateBranchRoomMaterial W) i
    let z:=texActualR6RangeExtraIndexMaterial W 1 loc
    let row:=texOriginalFailedSuffixBoundedCountCycle F guide low homeA homeB i x y
    texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest z x y=
      ⟨texActualR6MovingRangeSubRetagMaterial q W 1 off (texActualR6LateBranchRoomMaterial W)
        (texActualR6LateBranchExitMaterial q W) row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro off loc z row
  have prev:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 1 7 (by decide)
  have outside:z.val<texActualR6CoreOffsetMaterial W 7 := by
    change texActualR6CoreOffsetMaterial W 1+(off+i.val)<texActualR6CoreOffsetMaterial W 7
    change texActualR6CoreOffsetMaterial W 1+(70+11*W.lanes)≤texActualR6CoreOffsetMaterial W 7 at prev
    have cap:=i.isLt
    dsimp [off]
    omega
  unfold texActualR6FailedLateContinuationDirectMaterial
  rw [texActualR6FailedSuffixDirectOutsideMaterial W F guide low homeA stop homeB _ z x y (Or.inl outside)]
  exact texActualR6LateBranchExactRowMaterial W F guide low homeA homeB _ i x y

theorem texActualR6FailedLateContinuationShortRowMaterial {q p a b ar:Nat} (W:TexActualR6CoreWidthsMaterial)
    (hw:0<UnitRulerB (ConsumedPackedB a)) (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA:0<TexActualDetectorDeepRawA a) (hp:0<p)
    (F:TexSlotCounterLens b ar) (loB hiB guide:Fin b→Bool)
    (low homeA stop:Fin (TexActualSuccessShiftA p a)→Bool) (homeB:Fin ar→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin b→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) b)
    (i:Fin 10) (x:Fin (TexActualSuccessShiftA p a)) (y:Fin b) :
    let loc:=texActualR6MovingRangeSubLocalMaterial W 4 0 (texActualR6LateNextShortRoomMaterial W) i
    let z:=texActualR6RangeExtraIndexMaterial W 4 loc
    let row:=texActualR6LateNextShortTableMaterial hw ha hA hp F loB hiB i x y
    texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest z x y=
      ⟨texActualR6MovingRangeSubRetagMaterial q W 4 0 (texActualR6LateNextShortRoomMaterial W)
        (texActualR6LateNextShortExitMaterial q W) row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro loc z row
  have before7:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 4 7 (by decide)
  have out7:z.val<texActualR6CoreOffsetMaterial W 7 := by
    change texActualR6CoreOffsetMaterial W 4+(0+i.val)<texActualR6CoreOffsetMaterial W 7
    change texActualR6CoreOffsetMaterial W 4+10≤texActualR6CoreOffsetMaterial W 7 at before7
    have cap:=i.isLt
    omega
  have after1:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 1 4 (by decide)
  have out1:texActualR6CoreOffsetMaterial W 1+(50+(11*W.lanes+1))+19≤z.val := by
    change texActualR6CoreOffsetMaterial W 1+(50+(11*W.lanes+1))+19≤texActualR6CoreOffsetMaterial W 4+(0+i.val)
    change texActualR6CoreOffsetMaterial W 1+(70+11*W.lanes)≤texActualR6CoreOffsetMaterial W 4 at after1
    omega
  unfold texActualR6FailedLateContinuationDirectMaterial
  rw [texActualR6FailedSuffixDirectOutsideMaterial W F guide low homeA stop homeB _ z x y (Or.inl out7)]
  unfold texActualR6LateBranchDirectMaterial
  rw [texActualR6MovingRangeSubSuffixOutsideMaterial W 1 (50+(11*W.lanes+1)) (texActualR6LateBranchRoomMaterial W)
    (texOriginalFailedSuffixBoundedCountCycle F guide low homeA homeB) (texActualR6LateBranchExitMaterial q W) _ z x y (Or.inr out1)]
  exact texActualR6LateNextShortExactRowMaterial W hw ha hA hp F loB hiB rest i x y

end TwoTapes.Physical.Preparation
