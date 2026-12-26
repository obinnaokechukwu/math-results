module
public import WindowTexActualR6FailedSuffixAtReachedFlagMaterial
public import WindowTexActualR6LateBranchAtReachedFailedScanMaterial
public import WindowTexActualReachedQuietThenBranchWorkMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Actual failed clear/scan stops at the real flagged slot. The
initial ALo-start branch19 is then measured from that actual same S
configuration; both outcomes and the exact total quiet Work/fence
are derived, with original raw tape outside the counter. -/
theorem texActualR6FailedScanAndFirstBranchMeasuredMaterial {q qcore Q p a b raw k g uUnit vUnit : Nat}
    (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (C:TexActualLateCodeThreeBanksMaterial W.lanes (TexActualSuccessShiftA p a) b)
    (hw:0<UnitRulerB (ConsumedPackedB a)) (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA:0<TexActualDetectorDeepRawA a) (hp:0<p) (loB hiB:Fin b→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin b→Instruction (qcore+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) b)
    (lift:Fin (qcore+texActualR6CoreExtraMaterial W)→Fin Q) (S:Table Q (TexActualSuccessShiftA p a) b) (zero returned:Fin Q)
    (F : TexSlotCounterLens b raw) (guide : Fin b→Bool)
    (low homeA stop : Fin (TexActualSuccessShiftA p a)→Bool) (homeB : Fin raw→Bool)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 7),lift (texActualR6CoreModeMaterial qcore W 7 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 7)) x y,
      let cm:=texActualR6CoreModeMaterial qcore W 7 loc
      let z:=texActualR6RangeExtraIndexMaterial W 7 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (guideOld : Fin raw→Bool) (guideFactor : ∀ w,guide w=guideOld (F.oldWord w))
    (reached:Configuration Q (TexActualSuccessShiftA p a) b)
    (atMode:reached.state=lift (texActualR6MovingFailedClearModeMaterial qcore W))
    (A1 Bp Bc ALo maxA maxB : Int) (atA : reached.headA=A1) (atB : reached.headB=ALo)
    (u K m stopped : Nat) (up : 0<u) (mp : 0<m) (kp : 0<K) (uScale : u≤2*m)
    (stopLive : stopped<2^u) (high : ALo+Int.ofNat (u-1)=Bc-2) (span : ALo≤Bc-1)
    (nStopped:Nat) (stoppedEq:stopped=1+nStopped)
    (flagBase:Int→Fin (TexActualSuccessShiftA p a))
    (cap:∀ t≤6*m,texEpochSlotOneWindowCap (flagBase (A1+Int.ofNat t))=decide (t=6*m))
    (flags:∀ i≤nStopped,texEpochSlotOneWindowCap (flagBase (A1+Int.ofNat ((1+i)*(K*m))))=decide (i=nStopped))
    (protectedFields:∀ z,texEpochIncomingSlotProtected hp (reached.tapeA z)=texEpochIncomingSlotProtected hp (flagBase z))
    (stopField:∀ w,stop w=texEpochSlotOneWindowCap w)
    (rightChart : ∀ z,ALo≤z→z≤Bc-1→guide (reached.tapeB z)=decide (z=Bc-1))
    (ruler : ∀ i<u,let w:=reached.tapeB (ALo+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (putFirst putLater : Fin (TexActualSuccessShiftA p a)→Bool→Bool→Fin (TexActualSuccessShiftA p a))
    (allocatedSeed : Configuration 6 (TexActualSuccessShiftA p a) b) (allocated : Configuration q (TexActualSuccessShiftA p a) b)
    (guides : TexFrameSlotsActualPaintedGuides K m putFirst putLater allocatedSeed (2^u) allocated)
    (readFirst : ∀ y l h,low (putFirst y l h)=l) (readLater : ∀ y l h,low (putLater y l h)=l)
    (allocBase : allocatedSeed.headA=A1) (guideHeld : ∀ z,low (reached.tapeA z)=low (allocated.tapeA z))
    (allocMax : maxA=A1+Int.ofNat ((2^u)*(K*m)-1))
    (ownsA ownsB counterWrite : Int→Prop)
    (corridor : ∀ z,ALo≤z → z≤Bc-1 → ownsB z)
    (arith : ∀ i<u,ownsB (ALo+Int.ofNat i) ∧ counterWrite (ALo+Int.ofNat i))
    (wholeLease : ∀ i<2^u,∀ t<K*m,ownsA (allocatedSeed.headA+Int.ofNat (i*(K*m)+t)))
    (bRange : Bp≤ALo ∧ ALo≤maxB)
    (aChart : ∀ z,A1≤z→z≤maxA→homeA (reached.tapeA z)=decide (z=A1))
    (bChart : ∀ z,Bp≤z→z≤maxB→homeB (F.oldWord (reached.tapeB z))=decide (z=Bp))
    (aLease : ∀ z,A1≤z → z≤maxA → ownsA z) (bLease : ∀ z,Bp≤z → z≤maxB → ownsB z)
    (branchNonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 1),lift (texActualR6CoreModeMaterial qcore W 1 loc)≠zero)
    (branchRows:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 1)) x y,
      let cm:=texActualR6CoreModeMaterial qcore W 1 loc
      let z:=texActualR6RangeExtraIndexMaterial W 1 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (launch:Fin uUnit) (workHigh:Fin (TexActualSuccessShiftA p a)→Bool)
    (unit:OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl uUnit vUnit k g) (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) b) (Fin g))
    (fixed:Fin vUnit) (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (coins:CoinTable) (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) :
    let firstPaid:=(u+u)+(stopped*(1+(4*u+3+K*m))+1)
    let middle:=run S reached firstPaid
    let clock:=((Bc-1)-ALo).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u
    let homeTime:=(middle.headA-A1).toNat+1+((ALo-Bp).toNat+1)
    let P:=texUnitSplitOriginalProgram S zero returned launch workHigh unit
    let wrap (x:Configuration Q (TexActualSuccessShiftA p a) b):=texActualNonrootPhysicalWrap (u:=uUnit) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    firstPaid≤2*u+(2^u)*((K+12)*m)+1 ∧ stopped<2^u ∧
    (stopped+1<2^u → let tail:=clock+(1+K*m);let final:=run S reached (firstPaid+tail);
      final.state=lift (texActualR6CoreModeMaterial qcore W 4 ⟨0,by change 0<10; decide⟩) ∧
      final.headA=allocatedSeed.headA+Int.ofNat ((stopped+1)*(K*m)) ∧ final.headB=ALo ∧
      final.tapeA=reached.tapeA ∧
      (∀ z,F.oldWord (final.tapeB z)=F.oldWord (reached.tapeB z)) ∧
      (∀ z,(∀ i<u,z≠ALo+Int.ofNat i)→final.tapeB z=reached.tapeB z) ∧
      (∀ i<u,let w:=final.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
      texSlotCounterValue u (fun i=>F.digit (final.tapeB (ALo+Int.ofNat i)))=stopped+1 ∧
      Work (firstPaid+tail) (wrap reached)=some (wrap final,
        texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 firstPaid++
        texTwoTapeOriginalQuietReports (run S middle) cursor ordinal 0 tail) ∧
      (∀ t≤firstPaid+tail,∀ z rs,Work t (wrap reached)=some (z,rs) → ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) ∧
      ∀ t≤firstPaid+tail,ownsA (run S reached t).headA ∧ ownsB (run S reached t).headB) ∧
    (stopped+1=2^u → let tail:=clock+homeTime;let final:=run S reached (firstPaid+tail);
      final.state=lift (texActualR6ReturnedModeMaterial qcore W) ∧ final.headA=A1 ∧ final.headB=Bp ∧
      final.tapeA=reached.tapeA ∧
      (∀ z,F.oldWord (final.tapeB z)=F.oldWord (reached.tapeB z)) ∧
      (∀ z,(∀ i<u,z≠ALo+Int.ofNat i)→final.tapeB z=reached.tapeB z) ∧
      (∀ i<u,let w:=final.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
      texSlotCounterValue u (fun i=>F.digit (final.tapeB (ALo+Int.ofNat i)))=0 ∧
      Work (firstPaid+tail) (wrap reached)=some (wrap final,
        texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 firstPaid++
        texTwoTapeOriginalQuietReports (run S middle) cursor ordinal 0 tail) ∧
      (∀ t≤firstPaid+tail,∀ z rs,Work t (wrap reached)=some (z,rs) → ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) ∧
      ∀ t≤firstPaid+tail,ownsA (run S reached t).headA ∧ ownsB (run S reached t).headB)
 := by
  intro firstPaid middle clock homeTime P wrap Work
  obtain ⟨quiet,firstEq,mode,headA,headB,heldA,heldOld,heldOutside,marks,index,owned,capPaid⟩:=
    texActualR6FailedSuffixAtReachedFlagMaterial W hk C hw ha hA hp loB hiB rest lift S zero returned F guide low homeA stop homeB
      nonzero covered guideOld guideFactor reached atMode A1 Bp Bc ALo maxA maxB atA atB u K m stopped up mp kp uScale
      stopLive high span nStopped stoppedEq flagBase cap flags protectedFields stopField rightChart ruler putFirst putLater allocatedSeed allocated
      guides readFirst readLater allocBase guideHeld allocMax ownsA ownsB counterWrite corridor arith wholeLease bRange aChart bChart aLease bLease
      launch workHigh unit fixed source coins ordinal coin cursor latch
  rw [←firstEq] at mode headA headB heldA heldOld heldOutside marks index
  let initial:=phaseSpliceView (0:Fin 2) reached
  have branches:=texActualR6LateBranchAtReachedFailedScanMaterial W hk C hw ha hA hp loB hiB stop rest lift S zero returned F guide initial
    middle mode guideOld guideFactor Bc ALo span u stopped K m up kp mp stopLive high rightChart marks index heldA heldOld
    putFirst putLater allocatedSeed allocated guides low readFirst readLater guideHeld ownsA ownsB counterWrite corridor arith wholeLease
    A1 Bp maxA maxB allocBase allocMax headA headB bRange homeA homeB aChart bChart aLease bLease branchNonzero branchRows
    launch workHigh unit fixed source coins ordinal coin cursor latch
  obtain ⟨live,more,last⟩:=branches
  have quietJoin (tail:Nat)
      (own:∀ t≤tail,ownsA (run S middle t).headA ∧ ownsB (run S middle t).headB)
      (reports:∀ t≤tail,Work t (wrap middle)=some (wrap (run S middle t),texTwoTapeOriginalQuietReports (run S middle) cursor ordinal 0 t)) :=
    texActualReachedQuietThenBranchWorkMaterial S zero returned launch workHigh unit fixed source coins ordinal coin cursor latch
      reached firstPaid tail ownsA ownsB owned (texTwoTapeOriginalQuietReports (run S middle) cursor ordinal 0 tail)
      quiet (reports tail le_rfl) (fun t ht z rs h=>by
        have eq:wrap (run S middle t)=z:=congrArg Prod.fst (Option.some.inj ((reports t ht).symm.trans h))
        rw [←eq]
        exact own t ht) own
  refine ⟨capPaid,live,?_,?_⟩
  · intro bound tail final
    obtain ⟨finalMode,finalA,finalB,finalTapeA,finalOld,finalOutside,finalMarks,finalIndex,finalOwn,finalQuiet⟩:=more bound
    have joined:=quietJoin tail finalOwn finalQuiet
    have eq:final=run S middle tail:=joined.1
    have tape:final.tapeA=reached.tapeA:=by
      rw [eq]
      exact finalTapeA.trans heldA
    have old:∀ z,F.oldWord (final.tapeB z)=F.oldWord (reached.tapeB z):=by
      intro z
      rw [eq]
      exact (finalOld z).trans (heldOld z)
    have outside:∀ z,(∀ i<u,z≠ALo+Int.ofNat i)→final.tapeB z=reached.tapeB z:=by
      intro z miss
      rw [eq]
      exact (finalOutside z miss).trans (heldOutside z miss)
    refine ⟨?_,?_,?_,tape,old,outside,?_,?_,joined.2.1,joined.2.2.1,joined.2.2.2⟩
    · rw [eq]
      exact finalMode
    · rw [eq]
      exact finalA
    · rw [eq]
      exact finalB
    · rw [eq]
      exact finalMarks
    · rw [eq]
      exact finalIndex
  · intro bound tail final
    obtain ⟨finalMode,finalA,finalB,finalTapeA,finalOld,finalOutside,finalMarks,finalIndex,finalOwn,finalQuiet⟩:=last bound
    have joined:=quietJoin tail finalOwn finalQuiet
    have eq:final=run S middle tail:=joined.1
    have tape:final.tapeA=reached.tapeA:=by
      rw [eq]
      exact finalTapeA.trans heldA
    have old:∀ z,F.oldWord (final.tapeB z)=F.oldWord (reached.tapeB z):=by
      intro z
      rw [eq]
      exact (finalOld z).trans (heldOld z)
    have outside:∀ z,(∀ i<u,z≠ALo+Int.ofNat i)→final.tapeB z=reached.tapeB z:=by
      intro z miss
      rw [eq]
      exact (finalOutside z miss).trans (heldOutside z miss)
    refine ⟨?_,?_,?_,tape,old,outside,?_,?_,joined.2.1,joined.2.2.1,joined.2.2.2⟩
    · rw [eq]
      exact finalMode
    · rw [eq]
      exact finalA
    · rw [eq]
      exact finalB
    · rw [eq]
      exact finalMarks
    · rw [eq]
      exact finalIndex

end TwoTapes.Physical.Preparation
