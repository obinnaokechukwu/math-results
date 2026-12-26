module
public import WindowTexActualR6SelectedLateCodeThreePositiveBranchAfterActualRepaintMaterial
public import WindowTexActualLatePositiveParentPostBChartsMaterial
public import WindowTexActualLatePositivePostChildHeaderMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Actual reached positive strict return: transfer the eleven
original parent/child post-read charts from real station/pre/caller
custody, then invoke the literal measured range3/code3/branch19
rather than assuming a post result. The exact same S, actual R2,
and genuine original chart/fixed table are used. -/
theorem texActualR6SelectedLateCodeThreePositivePostFromAttainedStrictMaterial {q Q p a b0 hGuide g raw qa uUnit vUnit:Nat} (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (hg:0<hGuide) (h0:0<2*b0) (hc:0<TexFixedArithBase b0) (hb:0<ConsumedPackedB (TexFixedArithBase b0))
    (hB:0<TexFixedArithRaw b0) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hinner:0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b0))))
    (ha0:0<a) (hp:0<p) (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b0)))) (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b0)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b0))))) (gr:0<(TexEpochRecordGuideSize hGuide))
    (E:Fin p≃TexOriginalLogicalRecord W.lanes g) (filler:Fin p)
    (F:TexSlotCounterLens (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0) raw)
    (shortLoB shortHiB:Fin raw→Bool) (oldHome:Fin (UnitRulerB (TexFixedArithRaw b0))→Bool)
    (station child childFinish before:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (Bp Bc B0:Int) (K m s:Nat) (room:8≤K) (mp:0<m) (sp:0<s) (e:Nat) (ep:0<e)
    (scale:m=2^e) (atB:before.headB=Bc) (align:B0+Int.ofNat (m-1)=Bc-2)
    (shortChart:∀ i<m,let w:=station.tapeB (B0+Int.ofNat i);
      shortLoB (F.oldWord w)=decide (i=0) ∧ shortHiB (F.oldWord w)=decide (i+1=m))
    (parentSpan:Bp≤Bc-2)
    (homeChart:∀ z,Bp≤z → z≤Bc-2 → oldHome (stationaryTaggedSlotOld hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr (station.tapeB z)))))=decide (z=Bp))
    (parentChart:∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (station.tapeB (Bp+Int.ofNat i))))=decide (i+1=s))
    (ownsA ownsB grant:Int→Prop)
    (leaseA:∀ z,before.headA≤z → z≤before.headA+Int.ofNat (4*m) → ownsA z)
    (recordGrant:∀ i≤4*m,ownsA (before.headA+Int.ofNat i) ∧ grant (before.headA+Int.ofNat i))
    (cross:∀ i≤2,ownsB (Bc-2+Int.ofNat i))
    (childLease:∀ i≤e,ownsB (Bc+Int.ofNat i))
    (recordLease:∀ i≤4*m,ownsB ((Bc+Int.ofNat e)+Int.ofNat i))
    (opcodeLease:ownsB (Bc-1))
    (parentLease:∀ z,Bp≤z → z≤Bc-2 → ownsB z) (parentRead:∀ i≤s,ownsB (Bp+Int.ofNat i))
    (lease:∀ i<K*m,ownsA (before.headA+Int.ofNat i) ∧ grant (before.headA+Int.ofNat i))
    (park:ownsB before.headB) (back:∀ i≤2,ownsB (Bc-Int.ofNat i))
    (shortLease:∀ i<m,ownsB (B0+Int.ofNat i))
    (L:Nat) (center:Fin W.lanes→Nat) (left:∀ j,2*m≤center j) (right:∀ j,center j+2*m≤4*L)
    (marked:∀ j i,i≤4*L→(texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld gr (station.tapeB (Bp+Int.ofNat s+Int.ofNat i))) j).2=decide (i=center j))
    (writerHome:∀ i≤s+4*L,oldHome (stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld gr (station.tapeB (Bp+Int.ofNat i)))))))=decide (i=0))
    (writerLease:∀ i≤s+4*L,ownsB (Bp+Int.ofNat i))
    (writeStationary:∀ j i,i<4*m+1→grant (Bp+Int.ofNat s+Int.ofNat (center j-2*m+i)))
    (loB hiB guide:Fin (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)→Bool)
    (low homeA stop:Fin (TexActualSuccessShiftA p a)→Bool) (homeB:Fin raw→Bool)
    (u j:Nat) (up:0<u) (width:0<K*m) (ALo:Int)
    (span:Bp+Int.ofNat s≤Bc-1) (high:ALo+Int.ofNat (u-1)=Bc-2)
    (separate:Bp+Int.ofNat s+Int.ofNat (4*L)<ALo)
    (rightChart:∀ z,Bp+Int.ofNat s≤z → z≤Bc-1 → guide (station.tapeB z)=decide (z=Bc-1))
    (ruler:∀ i<u,let w:=station.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (actualIndex:texSlotCounterValue u (fun i=>F.digit (station.tapeB (ALo+Int.ofNat i)))=j)
    (putFirst putLater:Fin (TexActualSuccessShiftA p a)→Bool→Bool→Fin (TexActualSuccessShiftA p a))
    (allocatedSeed:Configuration 6 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (allocated:Configuration qa (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (guides:TexFrameSlotsActualPaintedGuides K m putFirst putLater allocatedSeed (2^u) allocated)
    (readFirst:∀ y l h,low (putFirst y l h)=l) (readLater:∀ y l h,low (putLater y l h)=l)
    (atA:before.headA=allocatedSeed.headA+Int.ofNat (j*(K*m)))
    (ownA:ownsA before.headA)
    (corridor:∀ z,Bp+Int.ofNat s≤z → z≤Bc-1 → ownsB z)
    (counterWrite:Int→Prop) (arith:∀ i<u,ownsB (ALo+Int.ofNat i) ∧ counterWrite (ALo+Int.ofNat i))
    (wholeLease:∀ i<2^u,∀ t<K*m,ownsA (allocatedSeed.headA+Int.ofNat (i*(K*m)+t)))
    (A1 maxA maxB:Int) (aRange:A1≤before.headA ∧ before.headA≤maxA) (bRange:Bp≤ALo ∧ ALo≤maxB)
    (bChart:∀ z,Bp≤z → z≤maxB → homeB (F.oldWord (station.tapeB z))=decide (z=Bp))
    (aLease:∀ z,A1≤z → z≤maxA → ownsA z) (bLease:∀ z,Bp≤z → z≤maxB → ownsB z)
    (guideFactor:∀ w,guide w=decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2)))
    (lowFactor:∀ x y,texActualMovingStageNavReadMaterial hN hw ha hA hp x=
      texActualMovingStageNavReadMaterial hN hw ha hA hp y → low x=low y)
    (homeAFactor:∀ x y,texActualMovingStageNavReadMaterial hN hw ha hA hp x=
      texActualMovingStageNavReadMaterial hN hw ha hA hp y → homeA x=homeA y)
    (homeBFactor:∀ x y,texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) x)=
      texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) y) →
      stationarySlotPayload (texEpochRecordGuidePos hg) x=stationarySlotPayload (texEpochRecordGuidePos hg) y →
      homeB (F.oldWord x)=homeB (F.oldWord y))
    (slotWidth:W.slotFactor=K) (jpos:0<j) (jLive:j<2^u) (allocBase:allocatedSeed.headA=A1)
    (lowCanonical:∀ w,low w=rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w)))
    (homeCanonical:∀ w,homeA w=texSelectedAllocatorRawOrigin ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    (shortLoFactor:∀ w,loB w=shortLoB (F.oldWord w))
    (shortHiFactor:∀ w,hiB w=shortHiB (F.oldWord w))
    (oldLow:∀ z,(∀ i<K*m,z≠before.headA+Int.ofNat i)→low (station.tapeA z)=low (allocated.tapeA z))
    (oldOrigin:∀ z,A1≤z → z≤maxA → (∀ i<K*m,z≠before.headA+Int.ofNat i)→homeA (station.tapeA z)=decide (z=A1))
    (baseBefore:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (atMode:before.state=lift (texActualR6MovingRangeSubModeMaterial q W 3 0
      (texActualR6LateReturnRepaintRoomMaterial W) (0:Fin (3+(W.slotFactor+11)+3))))
    (S:Table Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)) (zero:Fin Q)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 1),lift (texActualR6CoreModeMaterial q W 1 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 1)) x y,
      let C:=texActualLateCodeThreeSelectedBanksMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
      let cm:=texActualR6CoreModeMaterial q W 1 loc
      let z:=texActualR6RangeExtraIndexMaterial W 1 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB (texActualR6LateRangeThreeDirectMaterial W ha0 hN hw ha hA hp loB hiB baseBefore)) z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (paintNonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 3),lift (texActualR6CoreModeMaterial q W 3 loc)≠zero)
    (paintRows:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 3)) x y,
      let C:=texActualLateCodeThreeSelectedBanksMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
      let cm:=texActualR6CoreModeMaterial q W 3 loc
      let z:=texActualR6RangeExtraIndexMaterial W 3 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB (texActualR6LateRangeThreeDirectMaterial W ha0 hN hw ha hA hp loB hiB baseBefore)) z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (prePaid:Nat) (maxBound:maxB≤Bc-2)
    (beforeEq:before=run S childFinish 2) (childEq:child=run S station prePaid)
    (preEarlier:∀ z,z<Bc-1 → child.tapeB z=station.tapeB z)
    (childEarlier:∀ z,z<Bc → before.tapeB z=child.tapeB z)
    (bpGuideKept:texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (child.tapeB (Bc-1))=
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (station.tapeB (Bc-1)))
    (preAOutside:∀ z,z<before.headA ∨ before.headA+Int.ofNat (K*m)≤z → child.tapeA z=station.tapeA z)
    (childAOutside:∀ z,z<before.headA ∨ before.headA+Int.ofNat (K*m)≤z → before.tapeA z=child.tapeA z)
    (authoredChildHeader:∀ i<e,let w:=unitRulerOld hr (stationarySlotOld gr (child.tapeB (Bc+Int.ofNat i)));
      (texChildHeaderPackedWriter hd).token w=true ∧ (texChildHeaderPackedWriter hd).first w=decide (i=0) ∧
      (texChildHeaderPackedWriter hd).last w=decide (i+1=e))
    (headerHeld :
      let raw := packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
        (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b0)))) ha hinner
        (fun _=>false) (fun _=>false) (fun _=>false)
      let U := texActualOuterASelectedCountCodecMaterial
        (texOriginalActualOuterGuideCountCodec (texPreparedBankCountCodec hA hp hB hp hd hr raw) hg)
      ∀ i<e,
        let y := before.tapeB (Bc+Int.ofNat i)
        let x := child.tapeB (Bc+Int.ofNat i)
        (U.token (U.keepB y),U.first (U.keepB y),U.last (U.keepB y))=
          (U.token (U.keepB x),U.first (U.keepB x),U.last (U.keepB x)))
    (returned:Fin Q) (launch:Fin uUnit) (workHigh:Fin (TexActualSuccessShiftA p a)→Bool)
    (unit:OriginalPaperPreWorkProgram 2 W.lanes (TexUnitMountedControl uUnit vUnit W.lanes g)
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)) (Fin g))
    (fixed:Fin vUnit) (source:CommandSchedule (OriginalPaperParallelAction W.lanes (Fin g))) (coins:CoinTable)
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction W.lanes (Fin g)))) :
    let paintPaid:=2+((K*m+(K*m+(if K%2=0 then 1 else m)))+(m+(m+m)))+2
    let repainted:=run S before paintPaid
    let prepPaid:=(K*m+K*m+2)+(4*m+2)
    let readPaid:=((((4*m+1)+2)+e)+(4*m+1))+(((4*m+1)+(e+1))+1+((Bc-2-Bp).toNat+1+s))
    let n:=4*m+1
    let bill:=fun j:Fin W.lanes=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let writerPaid:=(List.ofFn bill).sum
    let seed:=repainted
    let total:=prepPaid+1+(readPaid+writerPaid)
    let reached:=run S seed total
    let clock:=((Bc-1)-(Bp+Int.ofNat s)).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u
    let homeTime:=(reached.headA-A1).toNat+1+((ALo-Bp).toNat+1)
    let P:=texUnitSplitOriginalProgram S zero returned launch workHigh unit
    let wrap (x:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)):=texActualNonrootPhysicalWrap (u:=uUnit) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    paintPaid≤(2*K+8)*m ∧ j<2^u ∧
    (j+1<2^u → let tail:=clock+(1+K*m);let final:=run S before (paintPaid+(total+tail));
      final.state=lift (texActualR6CoreModeMaterial q W 4 ⟨0,by change 0<10; decide⟩) ∧
      final.headA=allocatedSeed.headA+Int.ofNat ((j+1)*(K*m)) ∧ final.headB=ALo ∧
      final.tapeA=reached.tapeA ∧
      (∀ z,F.oldWord (final.tapeB z)=F.oldWord (reached.tapeB z)) ∧
      (∀ z,(∀ i<u,z≠ALo+Int.ofNat i)→final.tapeB z=reached.tapeB z) ∧
      texSlotCounterValue u (fun i=>F.digit (final.tapeB (ALo+Int.ofNat i)))=j+1 ∧
      Work (paintPaid+(total+tail)) (wrap before)=some (wrap final,
        texTwoTapeOriginalQuietReports (run S before) cursor ordinal 0 paintPaid++(
        texTwoTapeOriginalQuietReports (run S seed) cursor ordinal 0 total++
        texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 tail)) ∧
      (∀ t≤paintPaid+(total+tail),∀ (z:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q uUnit vUnit W.lanes g))
        (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
        (OriginalPaperParallelAction W.lanes (Fin g)))
      (rs:List (TrailingReport 2 (OriginalPaperParallelAction W.lanes (Fin g)) (Fin W.lanes→Fin g))),Work t (wrap before)=some (z,rs) → ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) ∧
      ∀ t≤paintPaid+(total+tail),ownsA (run S before t).headA ∧ ownsB (run S before t).headB) ∧
    (j+1=2^u → let tail:=clock+homeTime;let final:=run S before (paintPaid+(total+tail));
      final.state=lift (texActualR6ReturnedModeMaterial q W) ∧ final.headA=A1 ∧ final.headB=Bp ∧
      final.tapeA=reached.tapeA ∧
      (∀ z,F.oldWord (final.tapeB z)=F.oldWord (reached.tapeB z)) ∧
      (∀ z,(∀ i<u,z≠ALo+Int.ofNat i)→final.tapeB z=reached.tapeB z) ∧
      texSlotCounterValue u (fun i=>F.digit (final.tapeB (ALo+Int.ofNat i)))=0 ∧
      Work (paintPaid+(total+tail)) (wrap before)=some (wrap final,
        texTwoTapeOriginalQuietReports (run S before) cursor ordinal 0 paintPaid++(
        texTwoTapeOriginalQuietReports (run S seed) cursor ordinal 0 total++
        texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 tail)) ∧
      (∀ t≤paintPaid+(total+tail),∀ (z:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q uUnit vUnit W.lanes g))
        (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
        (OriginalPaperParallelAction W.lanes (Fin g)))
      (rs:List (TrailingReport 2 (OriginalPaperParallelAction W.lanes (Fin g)) (Fin W.lanes→Fin g))),Work t (wrap before)=some (z,rs) → ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) ∧
      ∀ t≤paintPaid+(total+tail),ownsA (run S before t).headA ∧ ownsB (run S before t).headB) := by
  have preB:∀ z,z<Bc-1 → (run S station prePaid).tapeB z=station.tapeB z:=by rw [←childEq]; exact preEarlier
  have childB:∀ z,z<Bc → (run S childFinish 2).tapeB z=(run S station prePaid).tapeB z:=by
    rw [←beforeEq,←childEq]
    exact childEarlier
  have rightHeld:guide ((run S station prePaid).tapeB (Bc-1))=guide (station.tapeB (Bc-1)):=by
    rw [←childEq]
    exact (guideFactor _).trans ((congrArg (fun n:Fin 2=>decide (n=(1:Fin 2))) bpGuideKept).trans (guideFactor _).symm)
  obtain ⟨shortNow,homeNow,parentNow,markedNow,writerNow,rightNow,rulerNow,indexNow,homeRawNow⟩:=
    texActualLatePositiveParentPostBChartsMaterial hp hd hh hr hg E S station childFinish prePaid F shortLoB shortHiB oldHome
      guide homeB Bp Bc B0 ALo maxB m s L u j mp up align high separate maxBound center preB childB rightHeld
      shortChart homeChart parentChart marked writerHome rightChart ruler actualIndex bChart
  rw [←beforeEq] at shortNow homeNow parentNow markedNow writerNow rightNow rulerNow indexNow homeRawNow
  let rawCodec:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b0)))) ha hinner
    (fun _=>false) (fun _=>false) (fun _=>false)
  have authoredNow:∀ i<e,let w:=unitRulerOld hr (stationarySlotOld gr ((run S station prePaid).tapeB (Bc+Int.ofNat i)));
      (texChildHeaderPackedWriter hd).token w=true ∧ (texChildHeaderPackedWriter hd).first w=decide (i=0) ∧
      (texChildHeaderPackedWriter hd).last w=decide (i+1=e):=by rw [←childEq]; exact authoredChildHeader
  have hHeld:=headerHeld
  rw [childEq,beforeEq] at hHeld
  obtain ⟨childLastNow,childFirstNow,_⟩:=
    texActualLatePositivePostChildHeaderMaterial hA hp hB hp hd hr hg rawCodec E hk S station childFinish prePaid e Bc authoredNow hHeld
  rw [←beforeEq] at childLastNow childFirstNow
  have rawOutside (z:Int)(outside:∀ i<K*m,z≠before.headA+Int.ofNat i):before.tapeA z=station.tapeA z:=by
    have interval:z<before.headA ∨ before.headA+Int.ofNat (K*m)≤z:=by
      by_cases below:z<before.headA
      · exact Or.inl below
      · by_cases above:before.headA+Int.ofNat (K*m)≤z
        · exact Or.inr above
        · have nonneg:0≤z-before.headA:=by omega
          let i:Nat:=(z-before.headA).toNat
          have cast:Int.ofNat i=z-before.headA:=Int.toNat_of_nonneg nonneg
          have liveInt:Int.ofNat i<Int.ofNat (K*m):=calc
            Int.ofNat i=z-before.headA:=cast
            _ < Int.ofNat (K*m):=by omega
          have live:i<K*m:=Int.ofNat_lt.mp liveInt
          exact False.elim (outside i live (by rw [cast]; omega))
    exact (childAOutside z interval).trans (preAOutside z interval)
  have lowNow (z:Int)(outside:∀ i<K*m,z≠before.headA+Int.ofNat i):low (before.tapeA z)=low (allocated.tapeA z):=
    (congrArg low (rawOutside z outside)).trans (oldLow z outside)
  have originNow (z:Int)(lo:A1≤z)(hi:z≤maxA)(outside:∀ i<K*m,z≠before.headA+Int.ofNat i):
      homeA (before.tapeA z)=decide (z=A1):=
    (congrArg homeA (rawOutside z outside)).trans (oldOrigin z lo hi outside)
  exact texActualR6SelectedLateCodeThreePositiveBranchAfterActualRepaintMaterial W hk hg h0 hc hb hB hN hw ha hA ha0 hp hd hh hr gr E filler
    F shortLoB shortHiB oldHome before Bp Bc B0 K m s room mp sp e ep scale atB align shortNow childLastNow childFirstNow
    parentSpan homeNow parentNow ownsA ownsB grant leaseA recordGrant cross childLease recordLease opcodeLease parentLease parentRead lease park back shortLease
    L center left right markedNow writerNow writerLease writeStationary loB hiB guide low homeA stop homeB
    u j up width ALo span high separate rightNow rulerNow indexNow putFirst putLater allocatedSeed allocated guides readFirst readLater atA ownA corridor
    counterWrite arith wholeLease A1 maxA maxB aRange bRange homeRawNow aLease bLease guideFactor lowFactor homeAFactor homeBFactor
    slotWidth jpos jLive allocBase lowCanonical homeCanonical shortLoFactor shortHiFactor lowNow originNow
    baseBefore lift atMode S zero nonzero covered paintNonzero paintRows returned launch workHigh unit fixed source coins ordinal coin cursor latch

end TwoTapes.Physical.Preparation
