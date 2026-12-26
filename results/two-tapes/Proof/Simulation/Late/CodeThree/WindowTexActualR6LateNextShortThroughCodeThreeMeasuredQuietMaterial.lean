module
public import WindowTexActualR6LateNextShortMeasuredQuietMaterial
public import WindowTexActualR6LateCodeThreeOtherDirectRowsMaterial
public import WindowTexActualR6FailedLateMountedSubrangesMaterial
public import WindowTexActualR6LateNextShortTableMaterial
public import WindowTexActualFixedOldQuietPhysicalPrefixMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Genuine late sibling next-short after the measured next-slot
branch. Ten literal physical modes, all-z navigation and incoming
data preserved, exactly one same-S paid quiet run to range2 stages0. -/
theorem texActualR6LateNextShortThroughCodeThreeMeasuredQuietMaterial {q Q p a b ar k g uUnit vUnit:Nat}
    (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (C:TexActualLateCodeThreeBanksMaterial W.lanes (TexActualSuccessShiftA p a) b)
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (E:Fin p≃TexOriginalLogicalRecord k g)
    (F:TexSlotCounterLens b ar) (loB hiB guide:Fin b→Bool)
    (low homeA stop:Fin (TexActualSuccessShiftA p a)→Bool) (homeB:Fin ar→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin b→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) b)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q) (S:Table Q (TexActualSuccessShiftA p a) b)
    (zero returned:Fin Q)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 4),lift (texActualR6CoreModeMaterial q W 4 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 4)) x y,
      let cm:=texActualR6CoreModeMaterial q W 4 loc
      let z:=texActualR6RangeExtraIndexMaterial W 4 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (c:Configuration 2 (TexActualSuccessShiftA p a) b) (entry:c.state=0)
    (ALo B0 Bc:Int) (u m:Nat) (up:0<u) (mp:0<m) (fit:u≤2*m)
    (atB:c.headB=ALo) (arithHigh:ALo+Int.ofNat (u-1)=Bc-2)
    (shortHigh:B0+Int.ofNat (m-1)=Bc-2)
    (arithChart:∀ i<u,let w:=c.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (shortChart:∀ i<m,let w:=c.tapeB (B0+Int.ofNat i); loB w=decide (i=0) ∧ hiB w=decide (i+1=m))
    (ownsA ownsB grant:Int→Prop)
    (leaseA:∀ i<m,ownsA (c.headA+Int.ofNat i) ∧ grant (c.headA+Int.ofNat i))
    (arithLease:∀ i<u,ownsB (ALo+Int.ofNat i)) (shortLease:∀ i<m,ownsB (B0+Int.ofNat i))
    (launch:Fin uUnit) (workHigh:Fin (TexActualSuccessShiftA p a)→Bool)
    (unit:OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl uUnit vUnit k g)
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) b) (Fin g))
    (fixed:Fin vUnit) (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (coins:CoinTable) (ordinal coin cursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) :
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    let shortRead:=texActualDetectorFixedShortRead hp ha hA
    let L:=texActualR6LateNextShortTableMaterial hw ha hA hp F loB hiB
    let localSeed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 c)
    let out:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 4 0 (texActualR6LateNextShortRoomMaterial W)
      (texActualR6LateNextShortExitMaterial q W) i)
    let seed:=texActualMovingRetagCfgMaterial out localSeed
    let paid:=u+(m+(m+m))+u
    let y:=run S seed paid
    let P:=texUnitSplitOriginalProgram S zero returned launch workHigh unit
    let wrap (x:Configuration Q (TexActualSuccessShiftA p a) b):=texActualNonrootPhysicalWrap (u:=uUnit) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    (∀ t≤paid,Work t (wrap seed)=some (wrap (run S seed t),texTwoTapeOriginalQuietReports (run S seed) cursor ordinal 0 t)) ∧
    (∀ t≤paid,run S seed t=texActualMovingRetagCfgMaterial out (run L localSeed t)) ∧
    y.state=lift (texActualR6CoreModeMaterial q W 2 ⟨0,by change 0<61+11*W.lanes; omega⟩) ∧
    y.headA=c.headA ∧ y.headB=ALo ∧ y.tapeB=c.tapeB ∧
    (∀ t≤paid,ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB) ∧
    (∀ i<m,let w:=y.tapeA (c.headA+Int.ofNat i);
      rulerLowBit (shortRead w)=decide (i=0) ∧ rulerHighBit (shortRead w)=decide (i+1=m)) ∧
    (∀ z,nav (y.tapeA z)=nav (c.tapeA z)) ∧
    (∀ z,(∀ i<m,z≠c.headA+Int.ofNat i)→y.tapeA z=c.tapeA z) ∧
    (∀ z j,texEpochIncomingSlotDatum hp E (y.tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) ∧ paid≤7*m := by
  intro nav shortRead L localSeed out seed paid y P wrap Work
  have baseCovered (loc:Fin (texActualR6CoreRangeWidthMaterial W 4)) (x:Fin (TexActualSuccessShiftA p a)) (v:Fin b) :
      let cm:=texActualR6CoreModeMaterial q W 4 loc
      let z:=texActualR6RangeExtraIndexMaterial W 4 loc
      let row:=texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest z x v
      S (lift cm) x v=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    intro cm z row
    have actual:=covered loc x v
    have eq:texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) z x v=row :=
      texActualR6LateCodeThreeOtherDirectRowsMaterial W hk C
        (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) 4 (by decide) loc x v
    change S (lift cm) x v=
      ⟨lift (texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) z x v).state,
        (texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) z x v).writeA,
        (texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) z x v).writeB,
        (texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) z x v).moveA,
        (texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) z x v).moveB⟩ at actual
    rw [eq] at actual
    exact actual
  exact texActualR6LateNextShortMeasuredQuietMaterial W hN hw ha hA hp E F loB hiB guide low homeA stop homeB rest
    lift S zero returned nonzero baseCovered c entry ALo B0 Bc u m up mp fit atB arithHigh shortHigh arithChart shortChart
    ownsA ownsB grant leaseA arithLease shortLease launch workHigh unit fixed source coins ordinal coin cursor latch

end TwoTapes.Physical.Preparation
