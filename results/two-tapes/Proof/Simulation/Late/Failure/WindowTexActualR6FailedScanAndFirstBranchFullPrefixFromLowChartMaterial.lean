module
public import WindowTexActualR6FailedSuffixAtReachedFlagCustodyFromLowChartMaterial
public import WindowTexActualR6LateBranchAtReachedFailedScanCustodyFromLowChartMaterial
public import WindowTexActualR6FailedScanAndFirstBranchMeasuredMaterial
public import WindowTexActualR6FailedSuffixAtReachedFlagMaterialFromLowChart
public import WindowTexActualR6LateBranchAtReachedFailedScanMaterialFromLowChart

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

theorem texActualR6FailedScanAndFirstBranchFullPrefixFromLowChartMaterial {q qcore Q p a b raw k g uUnit vUnit : Nat}
    (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (C:TexActualLateCodeThreeBanksMaterial W.lanes (TexActualSuccessShiftA p a) b)
    (hw:0<UnitRulerB (ConsumedPackedB a)) (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA:0<TexActualDetectorDeepRawA a) (hp:0<p) (loB hiB:Fin b→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin b→Instruction (qcore+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) b)
    (lift:Fin (qcore+texActualR6CoreExtraMaterial W)→Fin Q) (_inj:Function.Injective lift) (S:Table Q (TexActualSuccessShiftA p a) b) (zero returned:Fin Q)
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
    (allocatedBase : Int) (allocated : Configuration q (TexActualSuccessShiftA p a) b)
    (paintedLow : ∀ i<2^u,∀ t<K*m,low (allocated.tapeA (allocatedBase+Int.ofNat (i*(K*m)+t)))=decide (t=0))
    (allocBase : allocatedBase=A1) (guideHeld : ∀ z,low (reached.tapeA z)=low (allocated.tapeA z))
    (allocMax : maxA=A1+Int.ofNat ((2^u)*(K*m)-1))
    (ownsA ownsB counterWrite : Int→Prop)
    (corridor : ∀ z,ALo≤z → z≤Bc-1 → ownsB z)
    (arith : ∀ i<u,ownsB (ALo+Int.ofNat i) ∧ counterWrite (ALo+Int.ofNat i))
    (wholeLease : ∀ i<2^u,∀ t<K*m,ownsA (allocatedBase+Int.ofNat (i*(K*m)+t)))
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
      final.headA=allocatedBase+Int.ofNat ((stopped+1)*(K*m)) ∧ final.headB=ALo ∧
      final.tapeA=reached.tapeA ∧
      (∀ z,F.oldWord (final.tapeB z)=F.oldWord (reached.tapeB z)) ∧
      (∀ z,(∀ i<u,z≠ALo+Int.ofNat i)→final.tapeB z=reached.tapeB z) ∧
      (∀ i<u,let w:=final.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
      texSlotCounterValue u (fun i=>F.digit (final.tapeB (ALo+Int.ofNat i)))=stopped+1 ∧
      Work (firstPaid+tail) (wrap reached)=some (wrap final,
        texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 firstPaid++
        texTwoTapeOriginalQuietReports (run S middle) cursor ordinal 0 tail) ∧
      (∀ t≤firstPaid+tail,∀ z rs,Work t (wrap reached)=some (z,rs) → ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) ∧
      (∀ t≤firstPaid+tail,ownsA (run S reached t).headA ∧ ownsB (run S reached t).headB) ∧
      (∀ t<firstPaid+tail,(run S reached t).state≠lift (texActualR6ReturnedModeMaterial qcore W)) ∧
      (∀ t≤firstPaid+tail,(run S reached t).tapeA=reached.tapeA ∧ ∀ z,F.oldWord ((run S reached t).tapeB z)=F.oldWord (reached.tapeB z)) ∧
      ∀ t≤firstPaid+tail,∃ rs,Work t (wrap reached)=some (wrap (run S reached t),rs)) ∧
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
      (∀ t≤firstPaid+tail,ownsA (run S reached t).headA ∧ ownsB (run S reached t).headB) ∧
      (∀ t<firstPaid+tail,(run S reached t).state≠lift (texActualR6ReturnedModeMaterial qcore W)) ∧
      (∀ t≤firstPaid+tail,(run S reached t).tapeA=reached.tapeA ∧ ∀ z,F.oldWord ((run S reached t).tapeB z)=F.oldWord (reached.tapeB z)) ∧
      ∀ t≤firstPaid+tail,∃ rs,Work t (wrap reached)=some (wrap (run S reached t),rs))
 := by
  intro firstPaid middle clock homeTime P wrap Work
  obtain ⟨quiet,firstEq,mode,headA,headB,heldA,heldOld,heldOutside,marks,index,owned,capPaid,scanCustody⟩:=
    texActualR6FailedSuffixAtReachedFlagCustodyFromLowChartMaterial W hk C hw ha hA hp loB hiB rest lift _inj S zero returned F guide low homeA stop homeB
      nonzero covered guideOld guideFactor reached atMode A1 Bp Bc ALo maxA maxB atA atB u K m stopped up mp kp uScale
      stopLive high span nStopped stoppedEq flagBase cap flags protectedFields stopField rightChart ruler allocatedBase allocated paintedLow allocBase guideHeld allocMax ownsA ownsB counterWrite corridor arith wholeLease bRange aChart bChart aLease bLease
      launch workHigh unit fixed source coins ordinal coin cursor latch
  rw [←firstEq] at mode headA headB heldA heldOld heldOutside marks index
  let initial:=phaseSpliceView (0:Fin 2) reached
  have branches:=texActualR6LateBranchAtReachedFailedScanCustodyFromLowChartMaterial W hk C hw ha hA hp loB hiB stop rest lift _inj S zero returned F guide initial
    middle mode guideOld guideFactor Bc ALo span u stopped K m up kp mp stopLive high rightChart marks index heldA heldOld
    allocatedBase allocated low paintedLow guideHeld ownsA ownsB counterWrite corridor arith wholeLease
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
  have joinFields(tail:Nat)
      (branchProper:∀t<tail,(run S middle t).state≠lift (texActualR6ReturnedModeMaterial qcore W))
      (branchFields:∀t≤tail,(run S middle t).tapeA=middle.tapeA∧∀z,F.oldWord ((run S middle t).tapeB z)=F.oldWord (middle.tapeB z)):
      (∀t<firstPaid+tail,(run S reached t).state≠lift (texActualR6ReturnedModeMaterial qcore W)) ∧
      ∀t≤firstPaid+tail,(run S reached t).tapeA=reached.tapeA∧∀z,F.oldWord ((run S reached t).tapeB z)=F.oldWord (reached.tapeB z) := by
    constructor
    · intro t ht
      by_cases before:t≤firstPaid
      · exact (scanCustody t before).1
      · have date:firstPaid+(t-firstPaid)=t:= by omega
        rw [←date,texActualMovingRunAddMaterial]
        exact branchProper _ (by omega)
    · intro t ht
      by_cases before:t≤firstPaid
      · exact (scanCustody t before).2
      · have date:firstPaid+(t-firstPaid)=t:= by omega
        rw [←date,texActualMovingRunAddMaterial]
        have mid:=scanCustody firstPaid le_rfl
        have branch:=branchFields (t-firstPaid) (by omega)
        exact ⟨branch.1.trans mid.2.1,fun z=>(branch.2 z).trans (mid.2.2 z)⟩
  have joinWorkPrefixes(tail:Nat)
      (branchWork:∀ t≤tail,Work t (wrap middle)=some (wrap (run S middle t),texTwoTapeOriginalQuietReports (run S middle) cursor ordinal 0 t)):
      ∀t≤firstPaid+tail,∃ rs,Work t (wrap reached)=some (wrap (run S reached t),rs):= by
    intro t ht
    by_cases before:t≤firstPaid
    · exact ⟨_,quiet t before⟩
    · have date:firstPaid+(t-firstPaid)=t:= by omega
      have bound:t-firstPaid≤tail:= by omega
      refine ⟨texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 firstPaid++
        texTwoTapeOriginalQuietReports (run S middle) cursor ordinal 0 (t-firstPaid),?_⟩
      rw [←date,texActualMovingRunAddMaterial]
      simpa only [Nat.add_sub_cancel_left] using
        texUnitOriginalRunWorkJoin (originalPaperPreDriver P) source coins firstPaid (t-firstPaid)
          (wrap reached) (wrap middle) (wrap (run S middle (t-firstPaid)))
          (texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 firstPaid)
          (texTwoTapeOriginalQuietReports (run S middle) cursor ordinal 0 (t-firstPaid))
          (quiet firstPaid le_rfl) (branchWork _ bound)
  refine ⟨capPaid,live,?_,?_⟩
  · intro bound tail final
    obtain ⟨finalMode,finalA,finalB,finalTapeA,finalOld,finalOutside,finalMarks,finalIndex,finalOwn,finalQuiet,branchProper,branchFields⟩:=more bound
    have joined:=quietJoin tail finalOwn finalQuiet
    have eq:final=run S middle tail:=joined.1
    have tape:final.tapeA=reached.tapeA:= by
      rw [eq]
      exact finalTapeA.trans heldA
    have old:∀ z,F.oldWord (final.tapeB z)=F.oldWord (reached.tapeB z):= by
      intro z
      rw [eq]
      exact (finalOld z).trans (heldOld z)
    have outside:∀ z,(∀ i<u,z≠ALo+Int.ofNat i)→final.tapeB z=reached.tapeB z:= by
      intro z miss
      rw [eq]
      exact (finalOutside z miss).trans (heldOutside z miss)
    refine ⟨?_,?_,?_,tape,old,outside,?_,?_,joined.2.1,joined.2.2.1,joined.2.2.2,(joinFields tail branchProper branchFields).1,(joinFields tail branchProper branchFields).2,joinWorkPrefixes tail finalQuiet⟩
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
    obtain ⟨finalMode,finalA,finalB,finalTapeA,finalOld,finalOutside,finalMarks,finalIndex,finalOwn,finalQuiet,branchProper,branchFields⟩:=last bound
    have joined:=quietJoin tail finalOwn finalQuiet
    have eq:final=run S middle tail:=joined.1
    have tape:final.tapeA=reached.tapeA:= by
      rw [eq]
      exact finalTapeA.trans heldA
    have old:∀ z,F.oldWord (final.tapeB z)=F.oldWord (reached.tapeB z):= by
      intro z
      rw [eq]
      exact (finalOld z).trans (heldOld z)
    have outside:∀ z,(∀ i<u,z≠ALo+Int.ofNat i)→final.tapeB z=reached.tapeB z:= by
      intro z miss
      rw [eq]
      exact (finalOutside z miss).trans (heldOutside z miss)
    refine ⟨?_,?_,?_,tape,old,outside,?_,?_,joined.2.1,joined.2.2.1,joined.2.2.2,(joinFields tail branchProper branchFields).1,(joinFields tail branchProper branchFields).2,joinWorkPrefixes tail finalQuiet⟩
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
