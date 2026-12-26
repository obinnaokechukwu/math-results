module
public import WindowTexActualLateReachedStrictChildInputFromChartMaterial
public import WindowTexActualR6SelectedLateCodeThreePositivePostFromAttainedStrictMaterial
public import WindowTexActualAttainedPreStrictEnrichedIHThenCallerMaterial
public import WindowTexActualR6SelectedLateCodeThreePositivePostPrefixFromAttainedStrictMaterial
public import WindowTexActualSelectedLateStrictSlotCausalPostI4Material
public import WindowTexActualR6SelectedLateCodeThreePositiveStationaryChartFromAttainedStrictMaterial
public import WindowTexActualR6SelectedLateCodeThreePositiveNextPhysicalFromAttainedStrictMaterial
public import WindowTexActualLateStationCausalInvariantMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Same fixed S positive nonfirst late slot. A genuinely measured
pre segment provides actual child admission; one enriched smaller
IH produces the strict child and caller. Original station charts,
actual pre/caller custody and exact literal rows then measure every
post phase and the actual next stationary record. The causal datum
and relative tree are from that same physical execution. -/
theorem texActualSelectedLatePositiveCausalNonfirstSlotMaterialFrameCustodyAndNextChart {q Q p a b0 hGuide g qa uUnit vUnit:Nat} (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (hg:0<hGuide) (h0:0<2*b0) (hc:0<TexFixedArithBase b0) (hb:0<ConsumedPackedB (TexFixedArithBase b0))
    (hB:0<TexFixedArithRaw b0) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hinner:0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b0))))
    (ha0:0<a) (hp:0<p) (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b0)))) (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b0)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b0))))) (gr:0<(TexEpochRecordGuideSize hGuide))
    (E:Fin p≃TexOriginalLogicalRecord W.lanes g) (filler:Fin p)
    (F:TexSlotCounterLens (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0) (TexEpochRecordGuideSize hGuide*(8*(2*(p*(4*(4*(4*(4*(2*b0))))))))))
    (Fexact:F=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr))
    (shortLoB shortHiB:Fin (TexEpochRecordGuideSize hGuide*(8*(2*(p*(4*(4*(4*(4*(2*b0)))))))))→Bool) (oldHome:Fin (UnitRulerB (TexFixedArithRaw b0))→Bool)
    (station:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (Bp Bc B0:Int) (K m s:Nat) (room:8≤K) (mp:0<m) (sp:0<s) (e:Nat) (ep:0<e)
    (scale:m=2^e) (align:B0+Int.ofNat (m-1)=Bc-2)
    (shortChart:∀ i<m,let w:=station.tapeB (B0+Int.ofNat i);
      shortLoB (F.oldWord w)=decide (i=0) ∧ shortHiB (F.oldWord w)=decide (i+1=m))
    (actualShort:∀ i<m,let w:=stationarySlotOld gr (station.tapeB (B0+Int.ofNat i));
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i+1=m))
    (actualGuide:∀ z,Bp≤z → z≤Bc-1 → texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (station.tapeB z)=
      if z=Bp ∨ z=Bc-1 then 1 else 0)
    (actualCorrected:∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr (station.tapeB (Bp+Int.ofNat i)));
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e))
    (parentSpan:Bp≤Bc-2)
    (homeChart:∀ z,Bp≤z → z≤Bc-2 → oldHome (stationaryTaggedSlotOld hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr (station.tapeB z)))))=decide (z=Bp))
    (parentChart:∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (station.tapeB (Bp+Int.ofNat i))))=decide (i+1=s))
    (ownsA ownsB grant:Int→Prop)
    (leaseA:∀ z,station.headA≤z → z≤station.headA+Int.ofNat (4*m) → ownsA z)
    (recordGrant:∀ i≤4*m,ownsA (station.headA+Int.ofNat i) ∧ grant (station.headA+Int.ofNat i))
    (cross:∀ i≤2,ownsB (Bc-2+Int.ofNat i))
    (childLease:∀ i≤e,ownsB (Bc+Int.ofNat i))
    (recordLease:∀ i≤4*m,ownsB ((Bc+Int.ofNat e)+Int.ofNat i))
    (opcodeLease:ownsB (Bc-1))
    (parentLease:∀ z,Bp≤z → z≤Bc-2 → ownsB z) (parentRead:∀ i≤s,ownsB (Bp+Int.ofNat i))
    (lease:∀ i<K*m,ownsA (station.headA+Int.ofNat i) ∧ grant (station.headA+Int.ofNat i))
    (park:ownsB Bc) (back:∀ i≤2,ownsB (Bc-Int.ofNat i))
    (shortLease:∀ i<m,ownsB (B0+Int.ofNat i))
    (L:Nat) (center:Fin W.lanes→Nat) (left:∀ j,2*m≤center j) (right:∀ j,center j+2*m≤4*L)
    (marked:∀ j i,i≤4*L→(texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld gr (station.tapeB (Bp+Int.ofNat s+Int.ofNat i))) j).2=decide (i=center j))
    (writerHome:∀ i≤s+4*L,oldHome (stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld gr (station.tapeB (Bp+Int.ofNat i)))))))=decide (i=0))
    (writerLease:∀ i≤s+4*L,ownsB (Bp+Int.ofNat i))
    (writeStationary:∀ j i,i<4*m+1→grant (Bp+Int.ofNat s+Int.ofNat (center j-2*m+i)))
    (loB hiB guide:Fin (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)→Bool)
    (low homeA stop:Fin (TexActualSuccessShiftA p a)→Bool) (homeB:Fin (TexEpochRecordGuideSize hGuide*(8*(2*(p*(4*(4*(4*(4*(2*b0)))))))))→Bool)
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
    (atA:station.headA=allocatedSeed.headA+Int.ofNat (j*(K*m)))
    (ownA:ownsA station.headA)
    (corridor:∀ z,Bp+Int.ofNat s≤z → z≤Bc-1 → ownsB z)
    (counterWrite:Int→Prop) (arith:∀ i<u,ownsB (ALo+Int.ofNat i) ∧ counterWrite (ALo+Int.ofNat i))
    (wholeLease:∀ i<2^u,∀ t<K*m,ownsA (allocatedSeed.headA+Int.ofNat (i*(K*m)+t)))
    (A1 maxA maxB:Int) (aRange:A1≤station.headA ∧ station.headA≤maxA) (bRange:Bp≤ALo ∧ ALo≤maxB)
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
    (oldLow:∀ z,(∀ i<K*m,z≠station.headA+Int.ofNat i)→low (station.tapeA z)=low (allocated.tapeA z))
    (oldOrigin:∀ z,A1≤z → z≤maxA → (∀ i<K*m,z≠station.headA+Int.ofNat i)→homeA (station.tapeA z)=decide (z=A1))
    (baseBefore:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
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
    (zeroEntry returned peek:Fin Q) (retAway:returned≠zero) (peekAway:peek≠zero)
    (returnedCore:returned=lift (texActualR6ReturnedModeMaterial q W))
    (liftInj:Function.Injective lift)
    (nonreturn:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 1),lift (texActualR6CoreModeMaterial q W 1 loc)≠lift (texActualR6ReturnedModeMaterial q W))
    (resumeFor:Fin 4→Fin Q)
    (resumeCode3:resumeFor 3=lift (texActualR6MovingRangeSubModeMaterial q W 3 0
      (texActualR6LateReturnRepaintRoomMaterial W) (0:Fin (3+(W.slotFactor+11)+3))))
    (retRow:∀ x y,S returned x y=⟨peek,x,y,.stay,.left⟩)
    (peekRow:∀ x y,texActualLaneGuideCallerCode gr y≠0→S peek x y=⟨resumeFor (texActualLaneGuideCallerCode gr y),x,y,.stay,.right⟩)
    (launch:Fin uUnit) (workHigh:Fin (TexActualSuccessShiftA p a)→Bool)
    (unit:OriginalPaperPreWorkProgram 2 W.lanes (TexUnitMountedControl uUnit vUnit W.lanes g)
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)) (Fin g))
    (ctrl:Fin vUnit) (source:CommandSchedule (OriginalPaperParallelAction W.lanes (Fin g))) (coins:CoinTable)
    (childOrdinal childCoin childCursor:Nat) (childLatch:Option (LatchedInput (OriginalPaperParallelAction W.lanes (Fin g))))
    (epochStart price parentRow SB:Nat) (strict:e<s) (parentScale:L=2^s) (more:j+1<2^u)
    (parent:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (parentOrdinal parentCursor:Nat)
    (parentEntry logical:TexActualVirtualRecordMaterial W.lanes g)
    (centerEq:∀ l,texActualFixedRecordCoordinate parentEntry L (center l) l=logical.head l)
    (eScale:e=texShortExponent s) (arityScale:2^u=arity s) (blocksScale:SB=W.blocks+15)
    (bLayout:Bc=Bp+Int.ofNat s+Int.ofNat (4*L+1+(W.blocks+2)*m))
    (aLayout:station.headA=A1+Int.ofNat (j*(K*m)))
    (childDate:childCursor=parentCursor+j*m) (childOrder:childOrdinal=parentOrdinal+j*m)
    (origin:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q uUnit vUnit W.lanes g))
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)) (OriginalPaperParallelAction W.lanes (Fin g)))
    (writesA writesB:Int→Prop)
    (insideA:A1≤station.headA ∧ station.headA+Int.ofNat (K*m)≤A1+Int.ofNat (K*L))
    (insideB:Bp<Bc-1 ∧ Bc+Int.ofNat (SB*m)≤Bp+Int.ofNat (SB*L))
    (insideParentA:∀ z,ownsA z→A1≤z ∧ z<A1+Int.ofNat (K*L))
    (insideParentB:∀ z,ownsB z→Bp≤z ∧ z<Bp+Int.ofNat (SB*L))
    (headerBelow:∀ i<s,Bp+Int.ofNat i<Bc) :
    let A:=TexActualSuccessShiftA p a
    let B:=TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0
    let P:=texUnitSplitOriginalProgram S zero returned launch workHigh unit
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let child:=run S station prePaid
    let wrap:=fun z:Configuration Q A B=>texActualNonrootPhysicalWrap (u:=uUnit) z ctrl childOrdinal childCoin childCursor childLatch
    let x:=wrap station
    let rawCodec:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b0)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec (texPreparedBankCountCodec hA hp hB hp hd hr rawCodec) hg)
    let V:=texNestedChildRecordView hp (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p W.lanes g)
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let markedRead:=fun w l=>V.marked (U.keepB w) l
    let recordLeft:=texEpochRecordLeftRead hg
    let recordEnd:=fun w=>stationaryTaggedSlotLast (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr w)))
    let permanentA:=fun w:Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inl x)=>some (texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp x)
      | _=>none
    let stationaryB:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp h0 hc hb hB hd hh hr hg
    let headerObserve:=fun w:Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inr y)=>some (token y,first y,last y)
      | _=>none
    let fence:=fun z:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q uUnit vUnit W.lanes g)) (TexTwoTapeOriginalWord A B) (OriginalPaperParallelAction W.lanes (Fin g))=>
      ((ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))∧
        A1≤z.work.header.heads 0∧z.work.header.heads 0<A1+Int.ofNat (K*L)∧
        Bp≤z.work.header.heads 1∧z.work.header.heads 1<Bp+Int.ofNat (SB*L)) ∧
      (∀ i<s,headerObserve (z.work.tape (1,Bp+Int.ofNat i))=headerObserve (origin.work.tape (1,Bp+Int.ofNat i))) ∧
      (∀ j0,permanentA (z.work.tape (0,j0))=permanentA (origin.work.tape (0,j0)))
    let word:=fun w=>texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr w)
    let pRead:=fun w l=>(word w l).1
    let pMarked:=fun w l=>(word w l).2
    (∀ t≤prePaid,Work t x=some (wrap (run S station t),texTwoTapeOriginalQuietReports (run S station) childCursor childOrdinal 0 t)) →
    (∀ t≤prePaid,∀ z rs,Work t x=some (z,rs)→fence z) →
    (∀ t<prePaid,∀ z rs,Work t x=some (z,rs)→¬TexActualWrappedFrameAtReturned returned A1 Bp z) →
    (∀ z,z<Bc-1 → child.tapeB z=station.tapeB z) →
    (∀ z,z<station.headA ∨ station.headA+Int.ofNat (K*m)≤z → child.tapeA z=station.tapeA z) →
    texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (child.tapeB (Bc-1))=
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (station.tapeB (Bc-1)) →
    (∀ i<e,
      let w:=unitRulerOld hr (stationarySlotOld gr (child.tapeB (Bc+Int.ofNat i)))
      (texChildHeaderPackedWriter hd).token w=true ∧ (texChildHeaderPackedWriter hd).first w=decide (i=0) ∧
      (texChildHeaderPackedWriter hd).last w=decide (i+1=e)) →
    TexActualRecursiveFrameInputMaterial zero zeroEntry workHigh token first last U V source epochStart parentRow s K SB
      A1 Bp parent parentEntry parentOrdinal parentCursor ownsA ownsB writesA writesB →
    child.state=zeroEntry → child.headA=station.headA → child.headB=Bc →
    (∀ l i,i≤4*m →
      E (stationaryTaggedSlotData hp (texHeaderBody hd
        (unitRulerOld hr (stationarySlotOld gr (child.tapeB (Bc+Int.ofNat e+Int.ofNat i)))))) l=
      texSharedWindowLaneWord hp hd hh hr E
        (stationarySlotOld gr (station.tapeB ((Bp+Int.ofNat s)+Int.ofNat (center l-2*m+i)))) l) →
    (∀ i≤4*m,recordEnd (child.tapeB (Bc+Int.ofNat e+Int.ofNat i))=(if i=4*m then (1:Fin 2) else 0)) →
    (∀ i≤4*m,recordLeft (child.tapeB (Bc+Int.ofNat e+Int.ofNat i))=decide (i=0)) →
    unitRulerBits (stationarySlotOld gr (child.tapeB (Bc-1)))=texLateDirectReturnCode →
    TexActualVirtualStationaryColumns L pRead pMarked
      (fun i=>station.tapeB (Bp+Int.ofNat s+Int.ofNat i.val)) parentEntry logical →
    (∀ t row,t<s→∀ (Ac Bchild:Int)(c:Configuration Q A B)(lg:TexActualVirtualRecordMaterial W.lanes g)
      (virtual:Fin vUnit)(o co cur:Nat)(lat:Option (LatchedInput (OriginalPaperParallelAction W.lanes (Fin g)))),
      TexActualRecursiveFrameInputMaterial zero zeroEntry workHigh token first last U V source epochStart row t K SB
        Ac Bchild c lg o cur ownsA ownsB writesA writesB →
      (∀ i≤4*2^t,recordEnd (c.tapeB (Bchild+Int.ofNat t+Int.ofNat i))=(if i=4*2^t then (1:Fin 2) else 0)) →
      (∀ i≤4*2^t,recordLeft (c.tapeB (Bchild+Int.ofNat t+Int.ofNat i))=decide (i=0)) →
      TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read markedRead token first last permanentA stationaryB recordLeft
        epochStart price row t K SB Ac Bchild c lg virtual o co cur lat ownsA ownsB) →
    ∃ (y:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q uUnit vUnit W.lanes g)) (TexTwoTapeOriginalWord A B) (OriginalPaperParallelAction W.lanes (Fin g)))
      (next:Configuration Q A B)(nextCtrl:Fin vUnit)(nextOrdinal nextCoin nextCursor:Nat)
      (nextLatch:Option (LatchedInput (OriginalPaperParallelAction W.lanes (Fin g))))
      (out:TexActualVirtualRecordMaterial W.lanes g)
      (d:TexActualCausalFrameSlotDatumMaterial (TrailingReport 2 (OriginalPaperParallelAction W.lanes (Fin g)) (Fin W.lanes→Fin g)) (Fin W.lanes→Fin g)),
      d.prePaid=prePaid ∧
      d.postPaid=
        (2+((K*m+(K*m+(if K%2=0 then 1 else m)))+(m+(m+m)))+2)+
        (((K*m+K*m+2)+(4*m+2))+1+
          (((((4*m+1)+2)+e)+(4*m+1))+(((4*m+1)+(e+1))+1+((Bc-2-Bp).toNat+1+s))+
            (List.ofFn (fun j:Fin W.lanes=>center j+1+4*m+(4*m+1)+(4*m+1)+(s+center j+2*m+1+s))).sum))+
        (((Bc-1)-(Bp+Int.ofNat s)).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u+(1+K*m)) ∧
      Work (d.prePaid+2+d.postPaid+d.childPaid) x=some (y,d.rows) ∧
      texActualVirtualRun source (2^e) x.cursor logical=some (out,d.reports) ∧
      texActualExpectedEvents source x.cursor d.reports=some (texActualPhysicalEventTrace d.rows) ∧
      (∀ t≤d.prePaid+2+d.postPaid+d.childPaid,∀ z rs,Work t x=some (z,rs)→fence z) ∧
      TexActualCausalStrictSlotChildEvidenceMaterial P source coins read markedRead epochStart price e parentRow (2^u) j
        (x,logical) (y,out) d ∧
      (∀ t<d.prePaid+2+d.postPaid+d.childPaid,∀ z rs,Work t x=some (z,rs)→¬TexActualWrappedFrameAtReturned returned A1 Bp z) ∧
      y=texActualNonrootPhysicalWrap (u:=uUnit) next nextCtrl nextOrdinal nextCoin nextCursor nextLatch ∧
      next.state=lift (texActualR6CoreModeMaterial q W 4 ⟨0,by change 0<10; decide⟩) ∧
      next.headA=allocatedSeed.headA+Int.ofNat ((j+1)*(K*m)) ∧ next.headB=ALo ∧
      texSlotCounterValue u (fun i=>F.digit (next.tapeB (ALo+Int.ofNat i)))=j+1 ∧
      (∀ i≤4*L,stationaryB (y.work.tape (1,Bp+Int.ofNat s+Int.ofNat i))=
        stationaryB (x.work.tape (1,Bp+Int.ofNat s+Int.ofNat i))) ∧
      (∀ i≤4*L,recordLeft (next.tapeB (Bp+Int.ofNat s+Int.ofNat i))=
        recordLeft (station.tapeB (Bp+Int.ofNat s+Int.ofNat i))) ∧
      TexActualVirtualStationaryColumns L pRead pMarked
        (fun i=>next.tapeB (Bp+Int.ofNat s+Int.ofNat i.val)) parentEntry out ∧
      TexActualLatePhysicalChartMaterial ha0 hN hw ha hA hp hg h0 hc hb hB hd hr
        (lift (texActualR6CoreModeMaterial q W 4 ⟨0,by change 0<10; decide⟩)) returned allocated
        A1 maxA Bp Bc B0 ALo s e K m u (j+1) next := by
  intro A B P Work child wrap x rawCodec U V token first last read markedRead recordLeft recordEnd permanentA stationaryB headerObserve fence word pRead pMarked
    pre preFence preAvoid preEarlier preAOutside bpGuideKept authoredChildHeader parentInput childMode childHeadA childHeadB copied childEnd0 childLeft0 opcode prior ih
  have mScale:m=2^texShortExponent s:=scale.trans (congrArg (fun t:Nat=>(2:Nat)^t) eScale)
  have childPos:0<texShortExponent s:=by rw [←eScale]; exact ep
  have liveShort:j<arity s:=by rw [←arityScale]; exact jLive
  have childInputNative:=
    texActualLateReachedStrictChildInputFromChartMaterial hA hp hB hp hd hh hr hg rawCodec E hk zero zeroEntry workHigh source
      epochStart parentRow s j K W.blocks sp liveShort room A1 Bp station.headA Bc parent child station parentEntry logical center
      (by rw [←parentScale]; exact centerEq) (by rw [←mScale]; exact left)
      (by rw [←parentScale,←mScale]; exact right) parentOrdinal parentCursor childOrdinal childCursor ownsA ownsB writesA writesB
      (by rw [←blocksScale]; exact parentInput)
      (by rw [←parentScale,←mScale]; exact bLayout) (by rw [←mScale]; exact aLayout)
      (by rw [ite_eq_right (Nat.ne_of_gt childPos)]; exact childMode) childHeadA childHeadB
      (by rw [←eScale]; exact authoredChildHeader)
      (fun hz=>False.elim ((Nat.ne_of_gt childPos) hz))
      (by rw [←mScale,←eScale]; exact copied)
      (by rw [←parentScale]; exact prior)
      (by rw [←mScale,←eScale]; exact childLeft0) (by rw [←mScale,←eScale]; exact childEnd0)
      opcode (by rw [←mScale]; exact childDate) (by rw [←mScale]; exact childOrder)
  obtain ⟨_,_,nativeInput,childCode,_nativeLeft,_nativeEnd⟩:=childInputNative
  have childInput:TexActualRecursiveFrameInputMaterial zero zeroEntry workHigh token first last U V source epochStart (parentRow*2^u+j) e K SB
      station.headA Bc child logical childOrdinal childCursor ownsA ownsB writesA writesB := by
    rw [arityScale,eScale,blocksScale]
    exact nativeInput
  have childEnd:∀ i≤4*2^e,recordEnd (child.tapeB (Bc+Int.ofNat e+Int.ofNat i))=(if i=4*2^e then (1:Fin 2) else 0):=by
    rw [←scale]
    exact childEnd0
  have childLeft:∀ i≤4*2^e,recordLeft (child.tapeB (Bc+Int.ofNat e+Int.ofNat i))=decide (i=0):=by
    rw [←scale]
    exact childLeft0
  have strictA:A1≤station.headA ∧ station.headA+Int.ofNat (K*2^e)≤A1+Int.ofNat (K*2^s):=by rw [←scale,←parentScale]; exact insideA
  have strictB:Bp<Bc-1 ∧ Bc+Int.ofNat (SB*2^e)≤Bp+Int.ofNat (SB*2^s):=by rw [←scale,←parentScale]; exact insideB
  have preFenceStrict (t:Nat)(ht:t≤prePaid) z rs (actual:Work t x=some (z,rs)):
      ((ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))∧
        A1≤z.work.header.heads 0∧z.work.header.heads 0<A1+Int.ofNat (K*2^s)∧
        Bp≤z.work.header.heads 1∧z.work.header.heads 1<Bp+Int.ofNat (SB*2^s)) ∧
      (∀ i<s,headerObserve (z.work.tape (1,Bp+Int.ofNat i))=headerObserve (origin.work.tape (1,Bp+Int.ofNat i))) ∧
      (∀ j0,permanentA (z.work.tape (0,j0))=permanentA (origin.work.tape (0,j0))) := by
    rw [←parentScale]
    exact preFence t ht z rs actual
  obtain ⟨childPaid,childFinish,fixed,ordinal,coin,cursor,latch,childRows,out,tree,preWork,childWork,callerWork,preQuiet,_preFenceStrict,strictFence,preProper,
    childExit,strictExit,sourceCursor,cursorAt,ordinalAt,beginAt,stopAt,cert,two,childAOutside,childBOutside,headerHeld,_stationHeld,_positiveLeft⟩:=
    texActualAttainedPreStrictEnrichedIHThenCallerMaterial S zero zeroEntry returned peek retAway peekAway
      (texActualLaneGuideCallerCode gr) resumeFor 3 (by decide) retRow peekRow launch workHigh unit source coins read markedRead token first last U V
      permanentA stationaryB recordLeft recordEnd epochStart price s e parentRow (2^u) j K SB prePaid strict A1 Bp station.headA Bc
      station logical ctrl childOrdinal childCoin childCursor childLatch origin ownsA ownsB writesA writesB strictA strictB headerBelow opcodeLease
      pre preFenceStrict preAvoid childInput childEnd childLeft childCode ih
  let before:=run S childFinish 2
  have twoExact:before=⟨resumeFor 3,childFinish.tapeA,childFinish.tapeB,station.headA,Bc⟩:=two
  have headA:before.headA=station.headA:=by rw [twoExact]
  have atB:before.headB=Bc:=by rw [twoExact]
  have atMode:before.state=lift (texActualR6MovingRangeSubModeMaterial q W 3 0
      (texActualR6LateReturnRepaintRoomMaterial W) (0:Fin (3+(W.slotFactor+11)+3))):=by rw [twoExact]; exact resumeCode3
  have childEarlier (z:Int)(hz:z<Bc):before.tapeB z=child.tapeB z:=childBOutside z (Or.inl hz)
  have preOutsideA (z:Int)(hz:z<before.headA ∨ before.headA+Int.ofNat (K*m)≤z):child.tapeA z=station.tapeA z:=by
    rw [headA] at hz
    exact preAOutside z hz
  have resumedOutsideA (z:Int)(hz:z<before.headA ∨ before.headA+Int.ofNat (K*m)≤z):before.tapeA z=child.tapeA z:=by
    rw [headA,scale] at hz
    exact childAOutside z hz
  have retainedHeader:∀ i<e,
      let y:=before.tapeB (Bc+Int.ofNat i)
      let xx:=child.tapeB (Bc+Int.ofNat i)
      (U.token (U.keepB y),U.first (U.keepB y),U.last (U.keepB y))=
        (U.token (U.keepB xx),U.first (U.keepB xx),U.last (U.keepB xx)):=headerHeld
  have postPrefix:=
    texActualR6SelectedLateCodeThreePositivePostPrefixFromAttainedStrictMaterial W hk hg h0 hc hb hB hN hw ha hA hinner ha0 hp hd hh hr gr E filler
      F shortLoB shortHiB oldHome station child childFinish before Bp Bc B0 K m s room mp sp e ep scale atB align shortChart
      parentSpan homeChart parentChart ownsA ownsB grant (by rw [headA]; exact leaseA) (by rw [headA]; exact recordGrant) cross childLease recordLease opcodeLease
      parentLease parentRead (by rw [headA]; exact lease) (by rw [atB]; exact park) back shortLease
      L center left right marked writerHome writerLease writeStationary loB hiB guide low homeA stop homeB
      u j up width ALo span high separate rightChart ruler actualIndex putFirst putLater allocatedSeed allocated guides readFirst readLater
      (headA.trans atA) (by rw [headA]; exact ownA) corridor counterWrite arith wholeLease
      A1 maxA maxB (by rw [headA]; exact aRange) bRange bChart aLease bLease guideFactor lowFactor homeAFactor homeBFactor
      slotWidth jpos jLive allocBase lowCanonical homeCanonical shortLoFactor shortHiFactor
      (by rw [headA]; exact oldLow) (by rw [headA]; exact oldOrigin)
      baseBefore lift atMode S zero nonzero covered paintNonzero paintRows prePaid maxBound rfl rfl preEarlier childEarlier bpGuideKept
      preOutsideA resumedOutsideA authoredChildHeader retainedHeader returned returnedCore liftInj nonreturn launch workHigh unit fixed source coins ordinal coin cursor latch
  obtain ⟨paintVisits,paintAvoid,paintFields,codeVisits,codeAvoid,codeFields,_live,branchMore,_branchLast⟩:=postPrefix
  obtain ⟨branchVisits,branchAvoid,branchFields⟩:=branchMore more
  let paintPaid:=2+((K*m+(K*m+(if K%2=0 then 1 else m)))+(m+(m+m)))+2
  let codePaid:=((K*m+K*m+2)+(4*m+2))+1+
      (((((4*m+1)+2)+e)+(4*m+1))+(((4*m+1)+(e+1))+1+((Bc-2-Bp).toNat+1+s))+
        (List.ofFn (fun j:Fin W.lanes=>center j+1+4*m+(4*m+1)+(4*m+1)+(s+center j+2*m+1+s))).sum)
  let branchPaid:=((Bc-1)-(Bp+Int.ofNat s)).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u+(1+K*m)
  let after:=run S before (paintPaid+codePaid+branchPaid)
  let Wout:=fun z:Configuration Q A B=>texActualNonrootPhysicalWrap (u:=uUnit) z fixed ordinal coin cursor latch
  let y:=Wout after
  let callerRows:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction W.lanes (Fin g)) (Reply:=Fin W.lanes→Fin g) (run S childFinish) cursor ordinal 0 2
  let preRows:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction W.lanes (Fin g)) (Reply:=Fin W.lanes→Fin g) (run S station) childCursor childOrdinal 0 prePaid
  have childExitExact:TexActualVirtualExitMaterial source (2^e) childCursor (child.headB+Int.ofNat e) read markedRead child childFinish logical out childRows:=by
    rw [childHeadB]
    exact childExit
  have strictExitExact:TexActualVirtualExitMaterial source (2^e) childCursor (child.headB+Int.ofNat e) read markedRead child before logical out (childRows++callerRows):=by
    rw [childHeadB]
    exact strictExit
  have parentStrictFence (t:Nat)(ht:t≤childPaid+2) z rs (actual:Work t (wrap child)=some (z,rs)):
      fence z ∧ ¬TexActualWrappedFrameAtReturned returned A1 Bp z := by
    have h:=strictFence t ht z rs actual
    change (((ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))∧
      A1≤z.work.header.heads 0∧z.work.header.heads 0<A1+Int.ofNat (K*2^s)∧
      Bp≤z.work.header.heads 1∧z.work.header.heads 1<Bp+Int.ofNat (SB*2^s)) ∧
      (∀ i<s,headerObserve (z.work.tape (1,Bp+Int.ofNat i))=headerObserve (origin.work.tape (1,Bp+Int.ofNat i))) ∧
      (∀ j0,permanentA (z.work.tape (0,j0))=permanentA (origin.work.tape (0,j0)))) ∧
      ¬TexActualWrappedFrameAtReturned returned A1 Bp z at h
    rw [←parentScale] at h
    exact h
  rw [Fexact] at branchFields
  obtain ⟨d,preClock,_childClock,postClock,_sameTree,whole,virtual,events,allFence,evidence,proper,stationHeld,leftHeld⟩:=
    texActualSelectedLateStrictSlotCausalPostI4Material ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg hinner E hk
      S zero returned launch workHigh unit source coins read markedRead epochStart price e parentRow (2^u) j prePaid childPaid paintPaid codePaid branchPaid K SB L s A1 Bp
      child childFinish ctrl fixed childOrdinal childCoin childCursor ordinal coin cursor childLatch latch x origin logical out tree
      preRows childRows callerRows ownsA ownsB insideParentA insideParentB preWork childWork callerWork preQuiet preFence parentStrictFence preProper
      childExitExact strictExitExact sourceCursor cursorAt ordinalAt beginAt stopAt cert paintVisits codeVisits branchVisits
      paintAvoid codeAvoid branchAvoid paintFields codeFields branchFields
  have callerEcho:before.tapeB=childFinish.tapeB:=by rw [twoExact]
  have childExitScale:TexActualVirtualExitMaterial source m childCursor (Bc+Int.ofNat e) read markedRead child childFinish logical out childRows:=by rw [scale]; exact childExit
  have postWork:=
    texActualR6SelectedLateCodeThreePositivePostFromAttainedStrictMaterial W hk hg h0 hc hb hB hN hw ha hA hinner ha0 hp hd hh hr gr E filler
      F shortLoB shortHiB oldHome station child childFinish before Bp Bc B0 K m s room mp sp e ep scale atB align shortChart
      parentSpan homeChart parentChart ownsA ownsB grant (by rw [headA]; exact leaseA) (by rw [headA]; exact recordGrant) cross childLease recordLease opcodeLease
      parentLease parentRead (by rw [headA]; exact lease) (by rw [atB]; exact park) back shortLease
      L center left right marked writerHome writerLease writeStationary loB hiB guide low homeA stop homeB
      u j up width ALo span high separate rightChart ruler actualIndex putFirst putLater allocatedSeed allocated guides readFirst readLater
      (headA.trans atA) (by rw [headA]; exact ownA) corridor counterWrite arith wholeLease
      A1 maxA maxB (by rw [headA]; exact aRange) bRange bChart aLease bLease guideFactor lowFactor homeAFactor homeBFactor
      slotWidth jpos jLive allocBase lowCanonical homeCanonical shortLoFactor shortHiFactor
      (by rw [headA]; exact oldLow) (by rw [headA]; exact oldOrigin)
      baseBefore lift atMode S zero nonzero covered paintNonzero paintRows prePaid maxBound rfl rfl preEarlier childEarlier bpGuideKept
      preOutsideA resumedOutsideA authoredChildHeader retainedHeader returned launch workHigh unit fixed source coins ordinal coin cursor latch
  have nextPhysical:=
    texActualR6SelectedLateCodeThreePositiveNextPhysicalFromAttainedStrictMaterial W hk hg h0 hc hb hB hN hw ha hA hinner ha0 hp hd hh hr gr E filler
      F Fexact shortLoB shortHiB oldHome station child childFinish before Bp Bc B0 K m s room mp sp e ep scale atB align shortChart
      parentSpan homeChart parentChart ownsA ownsB grant (by rw [headA]; exact leaseA) (by rw [headA]; exact recordGrant) cross childLease recordLease opcodeLease
      parentLease parentRead (by rw [headA]; exact lease) (by rw [atB]; exact park) back shortLease
      L center left right marked writerHome writerLease writeStationary loB hiB guide low homeA stop homeB
      u j up width ALo span high separate rightChart ruler actualIndex putFirst putLater allocatedSeed allocated guides readFirst readLater
      (headA.trans atA) (by rw [headA]; exact ownA) corridor counterWrite arith wholeLease
      A1 maxA maxB (by rw [headA]; exact aRange) bRange bChart aLease bLease guideFactor lowFactor homeAFactor homeBFactor
      slotWidth jpos jLive allocBase lowCanonical homeCanonical shortLoFactor shortHiFactor
      (by rw [headA]; exact oldLow) (by rw [headA]; exact oldOrigin)
      baseBefore lift atMode S zero nonzero covered paintNonzero paintRows prePaid maxBound rfl rfl preEarlier childEarlier bpGuideKept
      preOutsideA resumedOutsideA authoredChildHeader retainedHeader (Nat.le_of_lt strict) more actualShort actualGuide actualCorrected returned launch workHigh unit fixed source coins ordinal coin cursor latch
  have stationChart:=
    texActualR6SelectedLateCodeThreePositiveStationaryChartFromAttainedStrictMaterial W hk hg h0 hc hb hB hN hw ha hA hinner ha0 hp hd hh hr gr E filler
      F shortLoB shortHiB oldHome station child childFinish before Bp Bc B0 K m s room mp sp e ep scale atB align shortChart
      parentSpan homeChart parentChart ownsA ownsB grant (by rw [headA]; exact leaseA) (by rw [headA]; exact recordGrant) cross childLease recordLease opcodeLease
      parentLease parentRead (by rw [headA]; exact lease) (by rw [atB]; exact park) back shortLease
      L center left right marked writerHome writerLease writeStationary loB hiB guide low homeA stop homeB
      u j up width ALo span high separate rightChart ruler actualIndex putFirst putLater allocatedSeed allocated guides readFirst readLater
      (headA.trans atA) (by rw [headA]; exact ownA) corridor counterWrite arith wholeLease
      A1 maxA maxB (by rw [headA]; exact aRange) bRange bChart aLease bLease guideFactor lowFactor homeAFactor homeBFactor
      slotWidth jpos jLive allocBase lowCanonical homeCanonical shortLoFactor shortHiFactor
      (by rw [headA]; exact oldLow) (by rw [headA]; exact oldOrigin)
      baseBefore lift atMode S zero nonzero covered paintNonzero paintRows prePaid maxBound rfl rfl preEarlier childEarlier bpGuideKept
      preOutsideA resumedOutsideA authoredChildHeader retainedHeader returned launch workHigh unit fixed source coins
      callerEcho parentEntry logical out childCursor childRows ordinal coin cursor latch childExitScale prior
  have finalChart:=stationChart.2.1 more
  have paidExact:paintPaid+codePaid+branchPaid=paintPaid+(codePaid+branchPaid):=Nat.add_assoc _ _ _
  have afterExact:after=run S before (paintPaid+(codePaid+branchPaid)):=congrArg (run S before) paidExact
  have finalChartExact:TexActualVirtualStationaryColumns L pRead pMarked
      (fun i=>after.tapeB (Bp+Int.ofNat s+Int.ofNat i.val)) parentEntry out:=by rw [afterExact]; exact finalChart
  obtain ⟨nextMode,nextA,nextB,_nextTape,_nextOld,_nextOutside,nextIndex,_nextWork,_nextFence,_nextOwned⟩:=postWork.2.2.1 more
  have nextModeExact:after.state=lift (texActualR6CoreModeMaterial q W 4 ⟨0,by change 0<10; decide⟩):=by rw [afterExact]; exact nextMode
  have nextAExact:after.headA=allocatedSeed.headA+Int.ofNat ((j+1)*(K*m)):=by rw [afterExact]; exact nextA
  have nextBExact:after.headB=ALo:=by rw [afterExact]; exact nextB
  have nextIndexExact:texSlotCounterValue u (fun i=>F.digit (after.tapeB (ALo+Int.ofNat i)))=j+1:=by rw [afterExact]; exact nextIndex
  have parentRaw (i:Nat)(hi:i≤4*L):before.tapeB (Bp+Int.ofNat s+Int.ofNat i)=station.tapeB (Bp+Int.ofNat s+Int.ofNat i) := by
    have cast:Int.ofNat i≤Int.ofNat (4*L):=Int.ofNat_le.mpr hi
    have nonneg:0≤Int.ofNat (u-1):=Int.natCast_nonneg _
    have below:Bp+Int.ofNat s+Int.ofNat i<Bc-1:=by omega
    exact (childEarlier _ (by omega)).trans (preEarlier _ below)
  have stationaryKeep (i:Nat)(hi:i≤4*L):stationaryB (y.work.tape (1,Bp+Int.ofNat s+Int.ofNat i))=
      stationaryB (x.work.tape (1,Bp+Int.ofNat s+Int.ofNat i)) := by
    have same:stationaryB (y.work.tape (1,Bp+Int.ofNat s+Int.ofNat i))=
      stationaryB ((Wout before).work.tape (1,Bp+Int.ofNat s+Int.ofNat i)):=stationHeld i hi
    have projected:(Wout before).work.tape (1,Bp+Int.ofNat s+Int.ofNat i)=x.work.tape (1,Bp+Int.ofNat s+Int.ofNat i) := by
      change some (Sum.inr (before.tapeB (Bp+Int.ofNat s+Int.ofNat i)))=
        some (Sum.inr (station.tapeB (Bp+Int.ofNat s+Int.ofNat i)))
      rw [parentRaw i hi]
    exact same.trans (congrArg stationaryB projected)
  have leftKeep (i:Nat)(hi:i≤4*L):recordLeft (after.tapeB (Bp+Int.ofNat s+Int.ofNat i))=
      recordLeft (station.tapeB (Bp+Int.ofNat s+Int.ofNat i)) := by
    have same:recordLeft (after.tapeB (Bp+Int.ofNat s+Int.ofNat i))=recordLeft (before.tapeB (Bp+Int.ofNat s+Int.ofNat i)):=leftHeld _
    exact same.trans (congrArg recordLeft (parentRaw i hi))
  have physicalChart:TexActualLatePhysicalChartMaterial ha0 hN hw ha hA hp hg h0 hc hb hB hd hr
      (lift (texActualR6CoreModeMaterial q W 4 ⟨0,by change 0<10; decide⟩)) returned allocated
      A1 maxA Bp Bc B0 ALo s e K m u (j+1) after := by
    unfold TexActualLatePhysicalChartMaterial
    left
    have pose:after.headA=A1+Int.ofNat ((j+1)*(K*m)):=by rw [nextAExact,allocBase]
    rw [Fexact] at nextIndexExact nextPhysical
    rw [afterExact]
    rw [afterExact] at nextModeExact pose nextBExact nextIndexExact
    exact ⟨more,nextModeExact,pose,nextBExact,nextIndexExact,nextPhysical⟩
  exact ⟨y,after,fixed,ordinal,coin,cursor,latch,out,d,preClock,postClock,whole,virtual,events,allFence,evidence,proper,rfl,
    nextModeExact,nextAExact,nextBExact,nextIndexExact,stationaryKeep,leftKeep,finalChartExact,physicalChart⟩

end TwoTapes.Physical.Preparation
