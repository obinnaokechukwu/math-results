module
public import WindowTexActualR6LateNextShortAtReachedBranchMaterial
public import WindowTexActualLateCodeThreeAllocatedSlotLowMaterial
public import WindowTexActualVirtualUnitCoordinateChartMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The actual next-slot short author, starting at the attained
branch19 range4 mode, reaches real range2 stage zero. Its native
physical tape equality preserves the whole original parent
stationary virtual chart, while true allocated navigation and
the newly authored short ruler furnish only the current slot
chart actually needed by late direct staging. -/
theorem texActualR6LateNextShortStageChartMaterial {q Q qa p a b ar k g uUnit vUnit:Nat}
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
    (K slotIndex:Nat) (live:slotIndex<2^u)
    (putFirst putLater:Fin (TexActualSuccessShiftA p a)→Bool→Bool→Fin (TexActualSuccessShiftA p a))
    (allocatedSeed:Configuration 6 (TexActualSuccessShiftA p a) b)
    (allocated:Configuration qa (TexActualSuccessShiftA p a) b)
    (guides:TexFrameSlotsActualPaintedGuides K m putFirst putLater allocatedSeed (2^u) allocated)
    (atA:reached.headA=allocatedSeed.headA+Int.ofNat (slotIndex*(K*m)))
    (readFirst:∀ w lo hi,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (putFirst w lo hi)))=lo)
    (readLater:∀ w lo hi,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (putLater w lo hi)))=lo)
    (guideHeld:∀ z,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (reached.tapeA z)))=
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (allocated.tapeA z))))
    (Lparent:Nat) (D:Int) (parentEntry current:TexActualVirtualRecordMaterial k g)
    (pRead:Fin b→Fin k→Fin g) (pMarked:Fin b→Fin k→Bool)
    (station:TexActualVirtualStationaryColumns Lparent pRead pMarked
      (fun i=>reached.tapeB (D+Int.ofNat i.val)) parentEntry current)
    (launch:Fin uUnit) (workHigh:Fin (TexActualSuccessShiftA p a)→Bool)
    (unit:OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl uUnit vUnit k g)
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) b) (Fin g))
    (fixed:Fin vUnit) (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (coins:CoinTable) (ordinal coin cursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) :
    let paid:=u+(m+(m+m))+u
    let y:=run S reached paid
    let P:=texUnitSplitOriginalProgram S zero returned launch workHigh unit
    let wrap (x:Configuration Q (TexActualSuccessShiftA p a) b):=texActualNonrootPhysicalWrap (u:=uUnit) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    (∀ t≤paid,Work t (wrap reached)=some (wrap (run S reached t),texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 t)) ∧
    y.state=lift (texActualR6CoreModeMaterial q W 2 ⟨0,by change 0<61+11*W.lanes; omega⟩) ∧
    y.headA=reached.headA ∧ y.headB=ALo ∧ y.tapeB=reached.tapeB ∧
    (∀ t≤paid,ownsA (run S reached t).headA ∧ ownsB (run S reached t).headB) ∧ paid≤7*m ∧
    (∀ i<m,let w:=stationarySlotOld (by decide:0<2) (y.tapeA (y.headA+Int.ofNat i));
      rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp w))=decide (i+1=m)) ∧
    (∀ t<K*m,let w:=stationarySlotOld (by decide:0<2) (y.tapeA (y.headA+Int.ofNat t));
      rulerLowBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hp w))=decide (t=0)) ∧
    TexActualVirtualStationaryColumns Lparent pRead pMarked
      (fun i=>y.tapeB (D+Int.ofNat i.val)) parentEntry current
 := by
  intro paid y P wrap Work
  obtain ⟨quiet,_,mode,headA,headB,heldB,owned,shortNow,navHeld,_,_,cap⟩:=
    texActualR6LateNextShortAtReachedBranchMaterial W hk C hN hw ha hA hp E F loB hiB guide low homeA stop homeB
      rest lift S zero returned nonzero covered old writerReached reached atMode ALo B0 Bc u m up mp fit atB arithHigh shortHigh
      arithChart shortChart writerShort branchHeld shortFactor ownsA ownsB grant leaseA arithLease shortLease
      launch workHigh unit fixed source coins ordinal coin cursor latch
  have headExact:y.headA=reached.headA:=headA
  have tapeExact:y.tapeB=reached.tapeB:=heldB
  have slotLow:=texActualLateCodeThreeAllocatedSlotLowMaterial K m (2^u) slotIndex live putFirst putLater
    allocatedSeed allocated reached guides (fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w)))
    readFirst readLater atA
  refine ⟨quiet,mode,headA,headB,heldB,owned,cap,?_,?_,?_⟩
  · intro i hi
    change rulerLowBit (texActualDetectorFixedShortRead hp ha hA (y.tapeA (y.headA+Int.ofNat i)))=decide (i=0) ∧
      rulerHighBit (texActualDetectorFixedShortRead hp ha hA (y.tapeA (y.headA+Int.ofNat i)))=decide (i+1=m)
    rw [headExact]
    exact shortNow i hi
  · intro t ht
    change rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (y.tapeA (y.headA+Int.ofNat t))))=decide (t=0)
    rw [headExact]
    have eq:texActualMovingStageNavReadMaterial hN hw ha hA hp (y.tapeA (reached.headA+Int.ofNat t))=
      texActualMovingStageNavReadMaterial hN hw ha hA hp (reached.tapeA (reached.headA+Int.ofNat t)):=navHeld _
    rw [eq]
    exact (guideHeld _).trans (slotLow t ht)
  · rw [tapeExact]
    exact station

end TwoTapes.Physical.Preparation
