module
public import WindowTexActualR6MovingRangeSubMaterial
public import WindowTexOriginalActualMovingReturnReadbackTable
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Physical late code3 return reauthors the actual nonfirst slot
using the existing measured whole/short painters. The producing
mode enters actual range1 reset mode0, not a guessed stationary pose. -/
def texActualR6LateReturnRepaintDoneMaterial (W:TexActualR6CoreWidthsMaterial) :
    Fin (3+(W.slotFactor+11)+3) :=
  phaseSpliceNewMode (3+(W.slotFactor+11)) (2:Fin 3)

theorem texActualR6LateReturnRepaintRoomMaterial (W:TexActualR6CoreWidthsMaterial) :
    0+(3+(W.slotFactor+11)+3)≤texActualR6CoreRangeWidthMaterial W 3 := by
  change 0+(3+(W.slotFactor+11)+3)≤3+(W.slotFactor+11)+3
  omega

def texActualR6LateReturnResetModeMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial) :
    Fin (q+texActualR6CoreExtraMaterial W) :=
  texActualR6CoreModeMaterial q W 1 ⟨0,by change 0<70+11*W.lanes; omega⟩

def texActualR6LateReturnRepaintExitMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial)
    (i:Fin (3+(W.slotFactor+11)+3)) : Option (Fin (q+texActualR6CoreExtraMaterial W)) :=
  if i=texActualR6LateReturnRepaintDoneMaterial W then some (texActualR6LateReturnResetModeMaterial q W) else none

def texActualR6LateRangeThreeDirectMaterial {q p a b:Nat} (W:TexActualR6CoreWidthsMaterial)
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (loB hiB:Fin b→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin b→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) b) :=
  texActualR6MovingRangeSubSuffixMaterial W 3 0 (texActualR6LateReturnRepaintRoomMaterial W)
    (texOriginalActualMovingRepaintTable (K:=W.slotFactor) h0 hN hw ha hA hp loB hiB)
    (texActualR6LateReturnRepaintExitMaterial q W) rest

theorem texActualR6LateRangeThreeExactRowMaterial {q p a b:Nat} (W:TexActualR6CoreWidthsMaterial)
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (loB hiB:Fin b→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin b→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) b)
    (i:Fin (3+(W.slotFactor+11)+3)) (x:Fin (TexActualSuccessShiftA p a)) (y:Fin b) :
    let loc:=texActualR6MovingRangeSubLocalMaterial W 3 0 (texActualR6LateReturnRepaintRoomMaterial W) i
    let z:=texActualR6RangeExtraIndexMaterial W 3 loc
    let row:=texOriginalActualMovingRepaintTable (K:=W.slotFactor) h0 hN hw ha hA hp loB hiB i x y
    texActualR6LateRangeThreeDirectMaterial W h0 hN hw ha hA hp loB hiB rest z x y=
      ⟨texActualR6MovingRangeSubRetagMaterial q W 3 0 (texActualR6LateReturnRepaintRoomMaterial W)
        (texActualR6LateReturnRepaintExitMaterial q W) row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro loc z row
  unfold texActualR6LateRangeThreeDirectMaterial
  exact texActualR6MovingRangeSubSuffixExactRowMaterial W 3 0 (texActualR6LateReturnRepaintRoomMaterial W)
    (texOriginalActualMovingRepaintTable (K:=W.slotFactor) h0 hN hw ha hA hp loB hiB)
    (texActualR6LateReturnRepaintExitMaterial q W) rest i x y

theorem texActualR6LateRangeThreeOtherRowsMaterial {q p a b:Nat} (W:TexActualR6CoreWidthsMaterial)
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (loB hiB:Fin b→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin b→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) b)
    (i:Fin 23) (away:i.val≠3) (loc:Fin (texActualR6CoreRangeWidthMaterial W i.val))
    (x:Fin (TexActualSuccessShiftA p a)) (y:Fin b) :
    let z:=texActualR6RangeExtraIndexMaterial W i loc
    texActualR6LateRangeThreeDirectMaterial W h0 hN hw ha hA hp loB hiB rest z x y=rest z x y := by
  intro z
  have locVal : z.val=texActualR6CoreOffsetMaterial W i.val+loc.val := rfl
  have outside : z.val<texActualR6CoreOffsetMaterial W 3+0 ∨
      texActualR6CoreOffsetMaterial W 3+0+(3+(W.slotFactor+11)+3)≤z.val := by
    by_cases left:i.val<3
    · left
      have separated:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) i.val 3 left
      change texActualR6CoreOffsetMaterial W i.val+texActualR6CoreRangeWidthMaterial W i.val≤texActualR6CoreOffsetMaterial W 3 at separated
      have cap:=loc.isLt
      omega
    · right
      have right:3<i.val := by omega
      have separated:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 3 i.val right
      change texActualR6CoreOffsetMaterial W 3+(3+(W.slotFactor+11)+3)≤texActualR6CoreOffsetMaterial W i.val at separated
      omega
  unfold texActualR6LateRangeThreeDirectMaterial
  exact texActualR6MovingRangeSubSuffixOutsideMaterial W 3 0 (texActualR6LateReturnRepaintRoomMaterial W)
    (texOriginalActualMovingRepaintTable (K:=W.slotFactor) h0 hN hw ha hA hp loB hiB)
    (texActualR6LateReturnRepaintExitMaterial q W) rest z x y outside

end TwoTapes.Physical.Preparation
