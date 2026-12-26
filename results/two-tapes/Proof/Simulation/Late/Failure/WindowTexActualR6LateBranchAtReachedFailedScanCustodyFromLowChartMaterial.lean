module
public import WindowTexActualR6LateBranchThroughCodeThreeCustodyFromLowChartMaterial
public import WindowTexActualR6LateBranchAtReachedFailedScanMaterial
public import WindowTexActualR6LateBranchThroughCodeThreeMeasuredQuietMaterialFromLowChart
public import WindowTexActualR6FailedScanToLateBranchMaterialFromLowChart
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

theorem texActualR6LateBranchAtReachedFailedScanCustodyFromLowChartMaterial {q qcore Q p a b raw k g uUnit vUnit : Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (hk:0<W.lanes) (C:TexActualLateCodeThreeBanksMaterial W.lanes (TexActualSuccessShiftA p a) b) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a) (hp:0<p)
    (loB hiB:Fin b→Bool) (stop:Fin (TexActualSuccessShiftA p a)→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin b→Instruction (qcore+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) b)
    (lift:Fin (qcore+texActualR6CoreExtraMaterial W)→Fin Q) (_inj:Function.Injective lift) (S:Table Q (TexActualSuccessShiftA p a) b) (zero returned:Fin Q)
    (F : TexSlotCounterLens b raw) (guide : Fin b → Bool) (initial : Configuration 2 (TexActualSuccessShiftA p a) b)
    (reached:Configuration Q (TexActualSuccessShiftA p a) b)
    (mode:reached.state=lift (texActualR6FailedSuffixLateBranchModeMaterial qcore W))
    (guideOld:Fin raw→Bool) (guideFactor:∀ w,guide w=guideOld (F.oldWord w))
    (Bc arithmeticLow : Int) (span:arithmeticLow≤Bc-1)
    (u j K m : Nat) (pos : 0<u) (kp:0<K) (mp:0<m) (live:j<2^u)
    (high : arithmeticLow+Int.ofNat (u-1)=Bc-2)
    (rightChart : ∀ z,arithmeticLow≤z → z≤Bc-1 → guide (initial.tapeB z)=decide (z=Bc-1))
    (ruler : ∀ i<u,let w := reached.tapeB (arithmeticLow+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (actualIndex : texSlotCounterValue u (fun i=>F.digit (reached.tapeB (arithmeticLow+Int.ofNat i)))=j)
    (heldA:reached.tapeA=initial.tapeA)
    (heldOld:∀ z,F.oldWord (reached.tapeB z)=F.oldWord (initial.tapeB z))
    (allocatedBase : Int) (allocated : Configuration q (TexActualSuccessShiftA p a) b)
    (low : Fin (TexActualSuccessShiftA p a) → Bool)
    (paintedLow : ∀ i<2^u,∀ t<K*m,low (allocated.tapeA (allocatedBase+Int.ofNat (i*(K*m)+t)))=decide (t=0))
    (guideHeld : ∀ z,low (initial.tapeA z)=low (allocated.tapeA z))
    (ownsA ownsB counterWrite : Int → Prop)
    (corridor : ∀ z,arithmeticLow≤z → z≤Bc-1 → ownsB z)
    (arith : ∀ i<u,ownsB (arithmeticLow+Int.ofNat i) ∧ counterWrite (arithmeticLow+Int.ofNat i))
    (wholeLease : ∀ i<2^u,∀ t<K*m,ownsA (allocatedBase+Int.ofNat (i*(K*m)+t)))
    (A1 Bp maxA maxB : Int)
    (allocBase:allocatedBase=A1) (allocMax:maxA=A1+Int.ofNat ((2^u)*(K*m)-1))
    (atA:reached.headA=A1+Int.ofNat (j*(K*m))) (atB:reached.headB=arithmeticLow)
    (bRange : Bp≤arithmeticLow ∧ arithmeticLow≤maxB)
    (homeA : Fin (TexActualSuccessShiftA p a) → Bool) (homeB : Fin raw → Bool)
    (aChart : ∀ z,A1≤z → z≤maxA → homeA (initial.tapeA z)=decide (z=A1))
    (bChart : ∀ z,Bp≤z → z≤maxB → homeB (F.oldWord (initial.tapeB z))=decide (z=Bp))
    (aLease : ∀ z,A1≤z → z≤maxA → ownsA z)
    (bLease : ∀ z,Bp≤z → z≤maxB → ownsB z)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 1),lift (texActualR6CoreModeMaterial qcore W 1 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 1)) x y,
      let cm:=texActualR6CoreModeMaterial qcore W 1 loc
      let z:=texActualR6RangeExtraIndexMaterial W 1 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (launch:Fin uUnit) (workHigh:Fin (TexActualSuccessShiftA p a)→Bool)
    (unit:OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl uUnit vUnit k g)
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) b) (Fin g))
    (fixed:Fin vUnit) (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (coins:CoinTable) (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) :
    let c:=phaseSpliceView (0:Fin 2) reached
    let seed:=reached
    let clock:=((Bc-1)-arithmeticLow).toNat+1+(1+((Bc-1)-1-arithmeticLow).toNat+1)+2*u
    let homeTime:=(c.headA-A1).toNat+1+((arithmeticLow-Bp).toNat+1)
    let P:=texUnitSplitOriginalProgram S zero returned launch workHigh unit
    let wrap (x:Configuration Q (TexActualSuccessShiftA p a) b):=texActualNonrootPhysicalWrap (u:=uUnit) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    j<2^u ∧
    (j+1<2^u → let paid:=clock+(1+K*m);let y:=run S seed paid;
      y.state=lift (texActualR6CoreModeMaterial qcore W 4 ⟨0,by change 0<10; decide⟩) ∧
      y.headA=allocatedBase+Int.ofNat ((j+1)*(K*m)) ∧ y.headB=arithmeticLow ∧ y.tapeA=c.tapeA ∧
      (∀ z,F.oldWord (y.tapeB z)=F.oldWord (c.tapeB z)) ∧
      (∀ z,(∀ i<u,z≠arithmeticLow+Int.ofNat i)→y.tapeB z=c.tapeB z) ∧
      (∀ i<u,let w:=y.tapeB (arithmeticLow+Int.ofNat i);F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
      texSlotCounterValue u (fun i=>F.digit (y.tapeB (arithmeticLow+Int.ofNat i)))=j+1 ∧
      (∀ t≤paid,ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB) ∧
      (∀ t≤paid,Work t (wrap seed)=some (wrap (run S seed t),texTwoTapeOriginalQuietReports (run S seed) cursor ordinal 0 t)) ∧
      (∀ t<paid,(run S seed t).state≠lift (texActualR6ReturnedModeMaterial qcore W)) ∧
      ∀ t≤paid,(run S seed t).tapeA=seed.tapeA ∧ ∀ z,F.oldWord ((run S seed t).tapeB z)=F.oldWord (seed.tapeB z)) ∧
    (j+1=2^u → let paid:=clock+homeTime;let y:=run S seed paid;
      y.state=lift (texActualR6ReturnedModeMaterial qcore W) ∧ y.headA=A1 ∧ y.headB=Bp ∧ y.tapeA=c.tapeA ∧
      (∀ z,F.oldWord (y.tapeB z)=F.oldWord (c.tapeB z)) ∧
      (∀ z,(∀ i<u,z≠arithmeticLow+Int.ofNat i)→y.tapeB z=c.tapeB z) ∧
      (∀ i<u,let w:=y.tapeB (arithmeticLow+Int.ofNat i);F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
      texSlotCounterValue u (fun i=>F.digit (y.tapeB (arithmeticLow+Int.ofNat i)))=0 ∧
      (∀ t≤paid,ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB) ∧
      (∀ t≤paid,Work t (wrap seed)=some (wrap (run S seed t),texTwoTapeOriginalQuietReports (run S seed) cursor ordinal 0 t)) ∧
      (∀ t<paid,(run S seed t).state≠lift (texActualR6ReturnedModeMaterial qcore W)) ∧
      ∀ t≤paid,(run S seed t).tapeA=seed.tapeA ∧ ∀ z,F.oldWord ((run S seed t).tapeB z)=F.oldWord (seed.tapeB z)) := by
  intro c seed clock homeTime P wrap Work
  obtain ⟨entry,atA0,atB0,right0,guide0,ruler0,index0,range0,homeA0,homeB0⟩:=
    texActualFailedScanLateBranchInputChartsMaterialFromLowChart F guide guideOld guideFactor low homeA homeB initial reached allocatedBase allocated
      A1 Bp Bc arithmeticLow maxA maxB u j K m kp mp live allocBase allocMax atA atB heldA heldOld ruler actualIndex guideHeld rightChart aChart bChart
  have own0:ownsA c.headA:=aLease _ range0.1 range0.2
  have actual:=texActualR6LateBranchThroughCodeThreeCustodyFromLowChartMaterial W hk C hw ha hA hp loB hiB stop rest lift _inj S zero returned
    F guide c entry arithmeticLow Bc arithmeticLow atB0 span u j K m pos (Nat.mul_pos kp mp) high right0 ruler0 index0
    allocatedBase allocated low paintedLow atA0 guide0 ownsA ownsB counterWrite own0
    corridor arith wholeLease A1 Bp maxA maxB range0 bRange homeA homeB homeA0 homeB0 aLease bLease nonzero covered
    launch workHigh unit fixed source coins ordinal coin cursor latch
  have seam:=texActualR6FailedScanToLateBranchSeedMaterial W lift reached mode
  have seamExact:texActualMovingRetagCfgMaterial
      (fun i=>lift (texActualR6MovingRangeSubRetagMaterial qcore W 1 (50+(11*W.lanes+1))
        (texActualR6LateBranchRoomMaterial W) (texActualR6LateBranchExitMaterial qcore W) i))
      (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 4 c))))=reached := seam
  have tapeA:c.tapeA=reached.tapeA:=rfl
  have tapeB:c.tapeB=reached.tapeB:=rfl
  have headA:c.headA=reached.headA:=rfl
  simp only [seamExact,tapeA,tapeB,headA] at actual
  have exactA:(phaseSpliceView (0:Fin 2) reached).tapeA=reached.tapeA:=rfl
  have exactB:(phaseSpliceView (0:Fin 2) reached).tapeB=reached.tapeB:=rfl
  have exactHead:(phaseSpliceView (0:Fin 2) reached).headA=reached.headA:=rfl
  simpa only [seed,clock,homeTime,P,wrap,Work,c,exactA,exactB,exactHead] using actual

end TwoTapes.Physical.Preparation
