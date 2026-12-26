module
public import WindowTexActualMovingNextSlotAuthorsShortGuideWithIncomingMaterial
public import WindowTexActualR6MovingRangeSubMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal selected current range4 physical ten-mode next short
author on the actual A carrier; identical actual constituent
tables as the already measured moving short author. No historical
allocator alias or independently assumed short guide. -/
def texActualR6LateNextShortTableMaterial {p a b ar:Nat}
    (hw:0<UnitRulerB (ConsumedPackedB a)) (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA:0<TexActualDetectorDeepRawA a) (hp:0<p) (F:TexSlotCounterLens b ar) (loB hiB:Fin b→Bool) :
    Table 10 (TexActualSuccessShiftA p a) b :=
    let short := texActualMovingNextSlotShortPutMaterial hw ha hA hp
    let shortRead := texActualDetectorFixedShortRead hp ha hA
    let low := fun w=>rulerLowBit (shortRead w)
    let seek := texOriginalSiblingCounterHighSeek (a:=TexActualSuccessShiftA p a) F.hi
    let author := phaseSpliceTable (texSlotKNavTable 1 short loB hiB)
      (phaseSpliceTable (texOriginalWritebackParkedALeftTable (b:=b) low)
        (texOriginalRetainedSeekParentRight (a:=TexActualSuccessShiftA p a) hiB) (1:Fin 2) (0:Fin 2))
      (1:Fin 2) (phaseSpliceOldMode 2 (0:Fin 2))
    let doneAuthor := phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2))
    let inlet := phaseSpliceTable seek author (1:Fin 2) (phaseSpliceOldMode 4 (0:Fin 2))
    let doneInlet := phaseSpliceNewMode 2 doneAuthor
    let back := texOriginalWritebackParkedBLeftTable (a:=TexActualSuccessShiftA p a) F.lo
    phaseSpliceTable inlet back doneInlet (0:Fin 2)

/-- Exact true selected physical next-short theorem with that
literal ten-mode table, including true retained incoming datum. -/
theorem texActualR6LateNextShortMeasuredMaterial {p a b ar k g : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (E : Fin p≃TexOriginalLogicalRecord k g)
    (F : TexSlotCounterLens b ar) (loB hiB : Fin b → Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) b) (entry : c.state=0)
    (ALo B0 Bc : Int) (u m : Nat) (up : 0<u) (mp : 0<m) (fit : u≤2*m)
    (atB : c.headB=ALo) (arithHigh : ALo+Int.ofNat (u-1)=Bc-2)
    (shortHigh : B0+Int.ofNat (m-1)=Bc-2)
    (arithChart : ∀ i<u,let w:=c.tapeB (ALo+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (shortChart : ∀ i<m,let w:=c.tapeB (B0+Int.ofNat i)
      loB w=decide (i=0) ∧ hiB w=decide (i+1=m))
    (ownsA ownsB grant : Int → Prop)
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i) ∧ grant (c.headA+Int.ofNat i))
    (arithLease : ∀ i<u,ownsB (ALo+Int.ofNat i))
    (shortLease : ∀ i<m,ownsB (B0+Int.ofNat i)) :
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    let shortRead:=texActualDetectorFixedShortRead hp ha hA
    let low:=fun w=>rulerLowBit (shortRead w)
    let high:=fun w=>rulerHighBit (shortRead w)
    let T:=texActualR6LateNextShortTableMaterial hw ha hA hp F loB hiB
    let R:=run T (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 c))
    let paid:=u+(m+(m+m))+u
    let y:=R paid
    (∀ t<paid,(R t).state≠phaseSpliceNewMode 8 (1:Fin 2)) ∧
    y.state=phaseSpliceNewMode 8 (1:Fin 2) ∧ y.headA=c.headA ∧ y.headB=ALo ∧ y.tapeB=c.tapeB ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ i<m,let w:=y.tapeA (c.headA+Int.ofNat i)
      low w=decide (i=0) ∧ high w=decide (i+1=m)) ∧
    (∀ z,nav (y.tapeA z)=nav (c.tapeA z)) ∧
    (∀ z,(∀ i<m,z≠c.headA+Int.ofNat i) → y.tapeA z=c.tapeA z) ∧
    (∀ z,∀ j,texEpochIncomingSlotDatum hp E (y.tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) ∧ paid≤7*m := by
  intro nav shortRead low high T R paid y
  exact texActualMovingNextSlotAuthorsShortGuideWithIncomingMaterial hN hw ha hA hp E F loB hiB c entry
    ALo B0 Bc u m up mp fit atB arithHigh shortHigh arithChart shortChart ownsA ownsB grant leaseA arithLease shortLease

theorem texActualR6LateNextShortRoomMaterial (W:TexActualR6CoreWidthsMaterial) : 0+10≤texActualR6CoreRangeWidthMaterial W 4 := by
  change 10≤10
  exact le_rfl

def texActualR6LateNextShortExitMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial) (i:Fin 10) :
    Option (Fin (q+texActualR6CoreExtraMaterial W)) :=
  if i=9 then some (texActualR6CoreModeMaterial q W 2 ⟨0,by change 0<61+11*W.lanes; omega⟩) else none

/-- Exact original range4 short author terminal9 enters range2
stages0 on its producing row. -/
def texActualR6LateNextShortDirectMaterial {q p a b ar:Nat} (W:TexActualR6CoreWidthsMaterial)
    (hw:0<UnitRulerB (ConsumedPackedB a)) (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA:0<TexActualDetectorDeepRawA a) (hp:0<p) (F:TexSlotCounterLens b ar) (loB hiB:Fin b→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin b→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) b) :=
  texActualR6MovingRangeSubSuffixMaterial W 4 0 (texActualR6LateNextShortRoomMaterial W)
    (texActualR6LateNextShortTableMaterial hw ha hA hp F loB hiB) (texActualR6LateNextShortExitMaterial q W) rest

theorem texActualR6LateNextShortExactRowMaterial {q p a b ar:Nat} (W:TexActualR6CoreWidthsMaterial)
    (hw:0<UnitRulerB (ConsumedPackedB a)) (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA:0<TexActualDetectorDeepRawA a) (hp:0<p) (F:TexSlotCounterLens b ar) (loB hiB:Fin b→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin b→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) b)
    (i:Fin 10) (x:Fin (TexActualSuccessShiftA p a)) (y:Fin b) :
    let loc:=texActualR6MovingRangeSubLocalMaterial W 4 0 (texActualR6LateNextShortRoomMaterial W) i
    let z:=texActualR6RangeExtraIndexMaterial W 4 loc
    let row:=texActualR6LateNextShortTableMaterial hw ha hA hp F loB hiB i x y
    texActualR6LateNextShortDirectMaterial W hw ha hA hp F loB hiB rest z x y=
      ⟨texActualR6MovingRangeSubRetagMaterial q W 4 0 (texActualR6LateNextShortRoomMaterial W)
        (texActualR6LateNextShortExitMaterial q W) row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro loc z row
  unfold texActualR6LateNextShortDirectMaterial
  exact texActualR6MovingRangeSubSuffixExactRowMaterial W 4 0 (texActualR6LateNextShortRoomMaterial W)
    (texActualR6LateNextShortTableMaterial hw ha hA hp F loB hiB) (texActualR6LateNextShortExitMaterial q W) rest i x y

end TwoTapes.Physical.Preparation
