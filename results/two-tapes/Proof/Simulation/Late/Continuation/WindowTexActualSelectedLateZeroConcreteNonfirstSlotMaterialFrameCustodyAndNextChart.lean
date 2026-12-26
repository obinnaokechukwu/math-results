module
public import WindowTexActualSelectedLateZeroMeasuredPreEndpointFieldsMaterial
public import WindowTexActualSelectedLateZeroCausalNonfirstSlotMaterialFrameCustodyAndNextChart
public import WindowTexActualSelectedLateZeroMeasuredPrePrefixMaterial
public import WindowTexActualSelectedLateZeroNextShortThenPreparedExactClockMaterial
public import WindowTexActualLateZeroMeasuredSlotBudgetMaterial
public import WindowTexActualLateZeroCompactOutcomeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual complete zero nonfirst slot from the attained parent
station itself. The selected range4/2 tables physically produce the
child and independent caller guide on the measured clock. The resulting
actual chart and original parent frame derive enriched I1, one smaller
IH, real two caller ticks, real post and next stationary invariant.
No measured pre, future child receipt or future post is a premise. -/
theorem texActualSelectedLateZeroConcreteNonfirstSlotMaterialFrameCustodyAndNextChart {q Q p a b0 hGuide g qa uUnit vUnit:Nat} (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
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
    (Bp Bc B0:Int) (K m s:Nat) (room:8≤K) (mp:0<m) (sp:0<s) (e:Nat) (ez:e=0)
    (scale:m=2^e) (align:B0+Int.ofNat (m-1)=Bc-2)
    (shortChart:∀ i<m,let w:=station.tapeB (B0+Int.ofNat i);
      shortLoB (F.oldWord w)=decide (i=0) ∧ shortHiB (F.oldWord w)=decide (i+1=m))
    (parentSpan:Bp≤Bc-2)
    (homeChart:∀ z,Bp≤z → z≤Bc-2 → oldHome (stationaryTaggedSlotOld hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr (station.tapeB z)))))=decide (z=Bp))
    (parentChart:∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (station.tapeB (Bp+Int.ofNat i))))=decide (i+1=s))
    (ownsA ownsB grant:Int→Prop)
    (leaseA:∀ z,station.headA≤z → z≤station.headA+Int.ofNat (4*m) → ownsA z)
    (recordGrant:∀ i≤4*m,ownsA (station.headA+Int.ofNat i) ∧ grant (station.headA+Int.ofNat i))
    (cross:∀ i≤2,ownsB (Bc-2+Int.ofNat i))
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
    (maxBound:maxB≤Bc-2)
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
    (workHighExact:∀ w,workHigh w=rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp
      (stationarySlotOld (by decide : 0<2) w))))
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
    (zeroCore:zero=lift (texActualR6ZeroModeMaterial q W))
    (headerBelow:∀ i<s,Bp+Int.ofNat i<Bc-1)
    (atALo:station.headB=ALo)
    (atMode4:station.state=lift (texActualR6CoreModeMaterial q W 4 ⟨0,by change 0<10; decide⟩))
    (fit:u≤2*m)
    (arithHigh:rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hd hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (station.tapeB (Bc-2)))))=true)
    (shortBChart:∀ i<m,let w:=stationarySlotOld (texEpochRecordGuidePos hg) (station.tapeB (B0+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i+1=m))
    (rawGuide:∀ z,Bp≤z → z≤Bc-1 → texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (station.tapeB z)=
      if z=Bp ∨ z=Bc-1 then 1 else 0)
    (tileChart:∀ t<K*m,let w:=stationarySlotOld (by decide:0<2) (station.tapeA (station.headA+Int.ofNat t))
      let nav:=texSelectedAllocatorNavRead hN hw ha hA hp w
      rulerLowBit (unitRulerBits nav)=decide (t=0))
    (corrected:∀ i<e,
      let w:=texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) (station.tapeB (Bp+Int.ofNat i)))
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e))
    (preCodeWrite:writesB (Bc-1))
    (preRecordWrite:∀ i≤4*m,writesB (Bc+Int.ofNat e+Int.ofNat i))
    (preZeroGrant:writesB Bc)
    (preRest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (nonzero2:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 2),lift (texActualR6CoreModeMaterial q W 2 loc)≠zero)
    (nonzero4:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 4),lift (texActualR6CoreModeMaterial q W 4 loc)≠zero)
    (nonreturn2:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 2),lift (texActualR6CoreModeMaterial q W 2 loc)≠returned)
    (nonreturn4:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 4),lift (texActualR6CoreModeMaterial q W 4 loc)≠returned)
    (covered2:let C:=texActualR6SelectedLateRangeTwoConcreteBanksMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg hk E
      ∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 2)) x y,
      let cm:=texActualR6CoreModeMaterial q W 2 loc
      let zz:=texActualR6RangeExtraIndexMaterial W 2 loc
      let row:=texActualR6LateRangeTwoDirectMaterial W C preRest zz x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (covered4:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 4)) x y,
      let C:=texActualLateCodeThreeSelectedBanksMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
      let cm:=texActualR6CoreModeMaterial q W 4 loc
      let zz:=texActualR6RangeExtraIndexMaterial W 4 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB preRest) zz x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) :
    let A:=TexActualSuccessShiftA p a
    let B:=TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0
    let P:=texUnitSplitOriginalProgram S zero returned launch workHigh unit
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let firstPaid:=u+(m+(m+m))+u
    let middle:=run S station firstPaid
    let localCfg:=phaseSpliceView (0:Fin 2) middle
    let preC:=texActualR6SelectedLateRangeTwoConcreteBanksMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg hk E
    let prePaid:=firstPaid+(texActualLateZeroCompactOutcomeMaterial preC localCfg Bp Bc m s u center).1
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
    fence x →
    TexActualRecursiveFrameInputMaterial zero zeroEntry workHigh token first last U V source epochStart parentRow s K SB
      A1 Bp parent parentEntry parentOrdinal parentCursor ownsA ownsB writesA writesB →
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
          ((((4*m+1)+2)+(4*m+1))+(((4*m+1)+1)+1+((Bc-2-Bp).toNat+1+s))+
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
        A1 maxA Bp Bc B0 ALo s e K m u (j+1) next ∧
      d.prePaid+2+d.postPaid≤(5*K+150+6*(W.blocks+2)+56*W.lanes)*L := by
  intro A B P Work firstPaid middle localCfg preC prePaid wrap x rawCodec U V token first last read markedRead recordLeft recordEnd permanentA stationaryB headerObserve fence word pRead pMarked atFence parentInput prior ih
  let C3:=texActualLateCodeThreeSelectedBanksMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
  have arithChart:let G:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
      ∀ i<u,G.hi (station.tapeB (ALo+Int.ofNat i))=decide (i+1=u) := by
    intro G i hi
    have eq:G=F:=Fexact.symm
    rw [eq]
    exact (ruler i hi).2
  have short4:∀ i<m,let w:=station.tapeB (B0+Int.ofNat i);loB w=decide (i=0) ∧ hiB w=decide (i+1=m) := by
    intro i hi
    simp only [shortLoFactor,shortHiFactor]
    exact shortChart i hi
  have shortFactor4 (x y:Fin B)(eq:F.oldWord x=F.oldWord y):loB x=loB y ∧ hiB x=hiB y:=
    ⟨(shortLoFactor x).trans ((congrArg shortLoB eq).trans (shortLoFactor y).symm),
      (shortHiFactor x).trans ((congrArg shortHiB eq).trans (shortHiFactor y).symm)⟩
  have hm:m=1:=by simp only [scale,ez,pow_zero]
  have recordGrantB (i:Nat)(hi:i≤4):ownsB (Bc+Int.ofNat i) ∧ writesB (Bc+Int.ofNat i):=by
    have bound:i≤4*m:=by rw [hm]; omega
    have own:=recordLease i bound
    have write:=preRecordWrite i bound
    rw [ez] at own write
    change ownsB (Bc+0+Int.ofNat i) at own
    change writesB (Bc+0+Int.ofNat i) at write
    rw [Int.add_zero] at own write
    exact ⟨own,write⟩
  have stationHeader:=atFence.2.1
  have stationPermanent:=atFence.2.2
  have measured:=
    texActualSelectedLateZeroMeasuredPrePrefixMaterial W ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg hk E station
      station.headA Bp Bc ALo B0 m s L K u mp sp up room rfl atALo bLayout high arithChart arithHigh align shortBChart center left right
      rawGuide parentSpan parentChart tileChart marked hm ownsA ownsB grant recordGrant (fun i hi=>(arith i hi).1)
      shortLease parentLease parentRead writerLease writesB writesB writesB corridor preCodeWrite
      recordGrantB preZeroGrant preRest lift S zero returned atMode4 nonzero2 covered2 C3 F loB hiB guide low homeA stop homeB
      nonzero4 nonreturn4 nonreturn2 returnedCore covered4 fit ruler short4 shortFactor4 launch workHigh unit ctrl source coins
      childOrdinal childCoin childCursor childLatch hinner A1 SB origin headerBelow insideParentA insideParentB stationHeader stationPermanent
  obtain ⟨_work,fullQuiet,_quiet,preFence,preAvoid,preOutsideA,preOutsideB,exactChild,_mode⟩:=measured
  let secondPaid:=(texActualLateZeroCompactOutcomeMaterial preC localCfg Bp Bc m s u center).1
  have rawFields:=
    @texActualSelectedLateZeroMeasuredPreEndpointFieldsMaterial q Q uUnit vUnit p a b0 hGuide g
      (TexEpochRecordGuideSize hGuide*(8*(2*(p*(4*(4*(4*(4*(2*b0)))))))))
      W ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg hk E station
      station.headA Bp Bc ALo B0 m s L K u mp sp up room rfl atALo bLayout high
      arithChart arithHigh align shortBChart center left right rawGuide parentSpan parentChart tileChart marked
      hm ownsA ownsB grant recordGrant (fun i hi=>(arith i hi).1) shortLease parentLease parentRead writerLease
      writesB writesB writesB corridor preCodeWrite recordGrantB preZeroGrant
      preRest lift S zero returned atMode4 nonzero2 covered2
      C3 F loB hiB guide low homeA stop homeB nonzero4 covered4 fit ruler short4 shortFactor4
      launch workHigh workHighExact unit ctrl source coins childOrdinal childCoin childCursor childLatch (run S middle secondPaid) rfl
  have childSeam:run S middle secondPaid=run S station prePaid:=exactChild
  let physicalFields (z:Configuration Q A B):Prop:=
    z.state=lift (texActualR6ZeroModeMaterial q W) ∧ z.headA=station.headA ∧ z.headB=Bc ∧
    unitRulerBits (stationarySlotOld (texEpochRecordGuidePos hg) (z.tapeB (Bc-1)))=texLateDirectReturnCode ∧
    (texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) (z.tapeB Bc)=false ∧ workHigh (z.tapeA station.headA)=true) ∧
    texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (z.tapeB (Bc-1))=
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (station.tapeB (Bc-1)) ∧
    (∀ l i,i≤4*m→ E (stationaryTaggedSlotData hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) (z.tapeB (Bc+Int.ofNat i)))))) l=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (station.tapeB ((Bp+Int.ofNat s)+Int.ofNat (center l-2*m+i)))) l) ∧
    (∀ i≤4*m,texEpochRecordLeftRead hg (z.tapeB (Bc+Int.ofNat i))=decide (i=0)) ∧
    ∀ i≤4*m,stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (z.tapeB (Bc+Int.ofNat i))))))=(if i=4*m then (1:Fin 2) else 0)
  have localFields:physicalFields (run S middle secondPaid):=by
    refine ⟨_mode,rawFields.headA,rawFields.headB,?_,⟨rawFields.token,?_⟩,?_,?_,?_,?_⟩
    · exact rawFields.opcode
    · exact rawFields.high
    · exact rawFields.bpGuide
    · exact rawFields.copied
    · exact rawFields.left
    · exact rawFields.endMark
  have actualFields:physicalFields (run S station prePaid):=childSeam ▸ localFields
  obtain ⟨actualMode,actualA,actualB,actualOpcode,actualUnit,bpGuideKept,actualCopied,actualLeft,actualEnd⟩:=actualFields
  have actualCopiedE:∀ l i,i≤4*m→ E (stationaryTaggedSlotData hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld gr ((run S station prePaid).tapeB (Bc+Int.ofNat e+Int.ofNat i)))))) l=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr (station.tapeB ((Bp+Int.ofNat s)+Int.ofNat (center l-2*m+i)))) l := by
    intro l i hi
    rw [ez]
    change E (stationaryTaggedSlotData hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld gr ((run S station prePaid).tapeB (Bc+0+Int.ofNat i)))))) l=_
    rw [Int.add_zero]
    exact actualCopied l i hi
  have actualLeftE:∀ i≤4*m,recordLeft ((run S station prePaid).tapeB (Bc+Int.ofNat e+Int.ofNat i))=decide (i=0):=by
    intro i hi
    rw [ez]
    change recordLeft ((run S station prePaid).tapeB (Bc+0+Int.ofNat i))=_
    rw [Int.add_zero]
    exact actualLeft i hi
  have actualEndE:∀ i≤4*m,recordEnd ((run S station prePaid).tapeB (Bc+Int.ofNat e+Int.ofNat i))=(if i=4*m then (1:Fin 2) else 0):=by
    intro i hi
    rw [ez]
    change recordEnd ((run S station prePaid).tapeB (Bc+0+Int.ofNat i))=_
    rw [Int.add_zero]
    exact actualEnd i hi
  have wholeBLease : ∀ i≤s+4*L,ownsB (Bp+Int.ofNat i):=writerLease
  have preExact:=
    texActualSelectedLateZeroNextShortThenPreparedExactClockMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg hk E station
      station.headA Bp Bc ALo B0 m s L K u mp sp up room rfl atALo bLayout high arithChart arithHigh align shortBChart center left right
      rawGuide parentSpan parentChart tileChart marked ownsA ownsB grant recordGrant (fun i hi=>(arith i hi).1)
      shortLease parentLease parentRead wholeBLease preRest lift S zero returned atMode4 C3 F loB hiB guide low homeA stop homeB
      nonzero4 covered4 fit ruler short4 shortFactor4 launch workHigh unit ctrl source coins childOrdinal childCoin childCursor childLatch
  have attained:=texActualSelectedLateZeroCausalNonfirstSlotMaterialFrameCustodyAndNextChart W hk hg h0 hc hb hB hN hw ha hA hinner ha0 hp hd hh hr gr E filler
    F Fexact shortLoB shortHiB oldHome station Bp Bc B0 K m s room mp sp e ez scale align shortChart shortBChart rawGuide corrected
    parentSpan homeChart parentChart ownsA ownsB grant leaseA recordGrant cross recordLease opcodeLease parentLease parentRead lease park back shortLease
    L center left right marked writerHome writerLease writeStationary loB hiB guide low homeA stop homeB u j up width ALo span high separate rightChart ruler actualIndex
    putFirst putLater allocatedSeed allocated guides readFirst readLater atA ownA corridor counterWrite arith wholeLease A1 maxA maxB aRange bRange bChart aLease bLease
    guideFactor lowFactor homeAFactor homeBFactor slotWidth jpos jLive allocBase lowCanonical homeCanonical shortLoFactor shortHiFactor oldLow oldOrigin baseBefore lift S zero
    nonzero covered paintNonzero paintRows prePaid maxBound zeroEntry returned peek retAway peekAway returnedCore liftInj nonreturn resumeFor resumeCode3 retRow peekRow
    launch workHigh unit ctrl source coins childOrdinal childCoin childCursor childLatch epochStart price parentRow SB strict parentScale more parent parentOrdinal parentCursor
    parentEntry logical centerEq eScale arityScale blocksScale bLayout aLayout childDate childOrder origin writesA writesB insideA insideB insideParentA insideParentB
    (fun i hi=>Int.lt_trans (headerBelow i hi) (by omega))
    fullQuiet preFence preAvoid (preOutsideB _ le_rfl) (preOutsideA _ le_rfl) bpGuideKept actualUnit parentInput
    (by rw [zeroCore]; exact actualMode) actualA actualB actualCopiedE actualEndE actualLeftE actualOpcode prior ih

  obtain ⟨y,next,nCtrl,nOrd,nCoin,nCur,nLatch,out,d,preClock,postClock,work,virtual,events,allFence,evidence,proper,wrapped,mode,headA,headB,index,stationaryKeep,leftKeep,chart,nextPhysical⟩:=attained
  have priceBound:=texActualLateZeroMeasuredSlotBudgetMaterial W.lanes W.blocks K L m s u d.prePaid d.postPaid false
    A1 Bp Bc ALo A1 center parentScale hm sp fit up bLayout span parentSpan high bRange.1
    ⟨Int.le_refl _,by omega⟩ right
  have bill:d.prePaid+2+d.postPaid≤(5*K+150+6*(W.blocks+2)+56*W.lanes)*L:=by
    apply priceBound
    · rw [preClock]
      exact preExact
    · exact postClock
  exact ⟨y,next,nCtrl,nOrd,nCoin,nCur,nLatch,out,d,preClock,postClock,work,virtual,events,allFence,evidence,proper,wrapped,mode,headA,headB,index,stationaryKeep,leftKeep,chart,nextPhysical,bill⟩

end TwoTapes.Physical.Preparation
