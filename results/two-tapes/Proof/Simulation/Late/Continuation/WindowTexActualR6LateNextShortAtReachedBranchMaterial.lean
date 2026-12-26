module
public import WindowTexActualR6LateNextShortThroughCodeThreeMeasuredQuietMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual reached nonlast branch19 endpoint is the actual next
short-bank seed. The original short ruler chart is transported
through the stationary writer and dedicated branch counter update
by proved physical observer custody, not assumed afresh. -/
theorem texActualR6LateNextShortAtReachedBranchMaterial {q Q p a b ar k g uUnit vUnit:Nat}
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
    (old:Configuration 2 (TexActualSuccessShiftA p a) b)
    (writerReached reached:Configuration Q (TexActualSuccessShiftA p a) b)
    (atMode:reached.state=lift (texActualR6CoreModeMaterial q W 4 ⟨0,by change 0<10; decide⟩))
    (ALo B0 Bc:Int) (u m:Nat) (up:0<u) (mp:0<m) (fit:u≤2*m)
    (atB:reached.headB=ALo) (arithHigh:ALo+Int.ofNat (u-1)=Bc-2)
    (shortHigh:B0+Int.ofNat (m-1)=Bc-2)
    (arithChart:∀ i<u,let w:=reached.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (shortChart:∀ i<m,let w:=old.tapeB (B0+Int.ofNat i); loB w=decide (i=0) ∧ hiB w=decide (i+1=m))
    (writerShort:∀ z,loB (writerReached.tapeB z)=loB (old.tapeB z) ∧ hiB (writerReached.tapeB z)=hiB (old.tapeB z))
    (branchHeld:∀ z,F.oldWord (reached.tapeB z)=F.oldWord (writerReached.tapeB z))
    (shortFactor:∀ x y,F.oldWord x=F.oldWord y → loB x=loB y ∧ hiB x=hiB y)
    (ownsA ownsB grant:Int→Prop)
    (leaseA:∀ i<m,ownsA (reached.headA+Int.ofNat i) ∧ grant (reached.headA+Int.ofNat i))
    (arithLease:∀ i<u,ownsB (ALo+Int.ofNat i)) (shortLease:∀ i<m,ownsB (B0+Int.ofNat i))
    (launch:Fin uUnit) (workHigh:Fin (TexActualSuccessShiftA p a)→Bool)
    (unit:OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl uUnit vUnit k g)
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) b) (Fin g))
    (fixed:Fin vUnit) (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (coins:CoinTable) (ordinal coin cursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) :
    let c:=phaseSpliceView (0:Fin 2) reached
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    let shortRead:=texActualDetectorFixedShortRead hp ha hA
    let L:=texActualR6LateNextShortTableMaterial hw ha hA hp F loB hiB
    let localSeed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 c)
    let out:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 4 0 (texActualR6LateNextShortRoomMaterial W)
      (texActualR6LateNextShortExitMaterial q W) i)
    let seed:=reached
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
  intro c nav shortRead L localSeed out seed paid y P wrap Work
  have shortNow (i:Nat) (hi:i<m):let w:=c.tapeB (B0+Int.ofNat i);
      loB w=decide (i=0) ∧ hiB w=decide (i+1=m) := by
    let z:=B0+Int.ofNat i
    obtain ⟨a,b⟩:=shortFactor _ _ (branchHeld z)
    obtain ⟨c0,d0⟩:=writerShort z
    obtain ⟨lo,high⟩:=shortChart i hi
    exact ⟨a.trans (c0.trans lo),b.trans (d0.trans high)⟩
  have actual:=texActualR6LateNextShortThroughCodeThreeMeasuredQuietMaterial W hk C hN hw ha hA hp E F loB hiB guide low homeA stop homeB
    rest lift S zero returned nonzero covered c rfl ALo B0 Bc u m up mp fit atB arithHigh shortHigh arithChart shortNow
    ownsA ownsB grant leaseA arithLease shortLease launch workHigh unit fixed source coins ordinal coin cursor latch
  have seam:=texActualR6LateBranchToShortSeedMaterial W lift reached atMode
  have exactSeam:texActualMovingRetagCfgMaterial
      (fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 4 0 (texActualR6LateNextShortRoomMaterial W)
        (texActualR6LateNextShortExitMaterial q W) i))
      (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 c))=reached := seam
  have tapeA:c.tapeA=reached.tapeA:=rfl
  have tapeB:c.tapeB=reached.tapeB:=rfl
  have headA:c.headA=reached.headA:=rfl
  simp only [exactSeam,tapeA,tapeB,headA] at actual
  have exactA:(phaseSpliceView (0:Fin 2) reached).tapeA=reached.tapeA:=rfl
  have exactB:(phaseSpliceView (0:Fin 2) reached).tapeB=reached.tapeB:=rfl
  have exactHead:(phaseSpliceView (0:Fin 2) reached).headA=reached.headA:=rfl
  simpa only [seed,paid,y,P,wrap,Work,nav,shortRead,L,localSeed,out,c,exactA,exactB,exactHead] using actual

end TwoTapes.Physical.Preparation
