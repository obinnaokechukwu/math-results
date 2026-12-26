module
public import WindowTexActualSelectedCompleteFixedConcreteMovingAdvanceMaterial
public import WindowTexActualSelectedCompleteFixedMovingReturnedPrefixFromLiveMaterial
public import WindowTexActualSelectedCompleteFixedMovingDetectorFromReturnedStageMaterial
public import WindowTexActualSelectedCompleteFixedMovingPassingEdgeFromActualReturnMaterial
public import WindowTexActualSelectedCompleteFixedMovingFailedEdgeFromActualReturnMaterial
public import WindowTexActualSelectedCompleteFixedMovingLastEdgeFromActualReturnMaterial
public import WindowTexActualMovingFailedGapFromMeasuredLiveDetectorMaterial
public import WindowTexActualSelectedCompleteFixedMovingLiveDisjointStopModesMaterial
public import WindowTexActualMovingHeadTubeFromPhysicalIndexMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The concrete selected moving advance is constructed from the actual
same parent and the strictly smaller enriched child induction hypothesis.
The one attained child is shared by all three measured continuations:
a passing physical detector advances the live state, a true last slot
returns to its parent, and an actual failed detector gives the original
node gap and reaches the late station. No future execution is supplied. -/
theorem texActualSelectedCompleteFixedConcreteMovingAdvanceMeasuredMaterial {k g K:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (s epochStart parentRow startupConstant:Nat) (positive:0<s) (room:8≤K) (A1 Bp:Int)
    (parentEntry:TexActualVirtualRecordMaterial k g) (parentOrdinal coin parentCursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB:Int→Prop):
    let a:=TexActualEpochBaseAMaterial X.C.perm X.C.guides
    let b0:=UnitRulerB X.base
    let A:=2*TexSelectedAllocatorFullA X.C.p a
    let B:=TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p b0
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.D X.C.E X.last
    let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.basePositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.E
    let Q:=0+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial pos.count close.count+1
    ∀ (parent:Configuration Q A B),
    let a:=TexActualEpochBaseAMaterial X.C.perm X.C.guides
    let b0:=UnitRulerB X.base
    let A:=2*TexSelectedAllocatorFullA X.C.p a
    let B:=TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p b0
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.D X.C.E X.last
    let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.basePositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.E
    let Q:=0+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial pos.count close.count+1
    let _S:=texActualSelectedCompleteFixedDecodedSentinelChoiceMaterial X hk K
    let P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let gr:=texEpochRecordGuidePos X.C.hPositive
    let rawCodec:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b0)))) X.A.ha X.B.hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let rawBase:=texPreparedBankCountCodec X.A.hA X.C.pPositive X.B.hB X.C.pPositive X.B.hd X.B.hr rawCodec
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec rawBase X.C.hPositive)
    let V:=texNestedChildRecordView X.C.pPositive (⟨fun d l=>(X.C.E d l).1,fun d l=>(X.C.E d l).2⟩ : TexStationaryRecordView X.C.p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let markedRead:=fun w l=>V.marked (U.keepB w) l
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let recordLeft:=fun w:Fin B=>texEpochRecordLeftRead X.C.hPositive w
    let recordEnd:=fun w:Fin B=>stationaryTaggedSlotLast (texHeaderBody X.B.hd (unitRulerOld X.B.hr (stationarySlotOld gr w)))
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let returned:=lift (texActualR6ReturnedModeMaterial 0 W)
    let zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let zeroEntry:=lift (texActualR6PreparedModeMaterial 0 W)
    let workHigh:=fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead X.A.ha X.A.hA X.C.pPositive (stationarySlotOld (by decide:0<2) w)))
    let permanentA:=fun w:Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inl x)=>some (texActualRootSelectedDeepAReadMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive x)
      | _=>none
    let stationaryB:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive
    let State:=TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q (10*B^5+1) 1 k g))
      (TexTwoTapeOriginalWord A B) (OriginalPaperParallelAction k (Fin g))
    let Packet:=TexActualLateFramePacketMaterial Q 1 A B k g
    let Datum:=TexActualCausalFrameSlotDatumMaterial (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) (Fin k→Fin g)
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let u:=texShortScale s
    let blocks:=k+10
    let SB:=blocks+15
    let slots:=arity s
    let price:=texOriginalActualFixedGlobalPrice k K blocks startupConstant
    let firstBill:=7*K+8*blocks+166+48*k+k*(7*K+190+2*(blocks+2)+2*k)
    let movingBill:=8*blocks+3*K+122+k*(221+2*blocks+4*k)
    let endingBill:=5*blocks+4*K+86+k*(102+3*K+2*k)
    let lateBill:=5*K+150+6*(blocks+2)+56*k
    let bill:=fun (d:Datum)=>d.prePaid+2+d.postPaid
    let XState:=State×TexActualVirtualRecordMaterial k g
    let B0:=Bp+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let Bc:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let ALo:=Bc-2-Int.ofNat (u-1)
    let maxA:=A1+Int.ofNat (K*L)-1
    let _maxB:=Bc-2
    let hs:0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b0)):=Nat.mul_pos (Nat.mul_pos X.B.hb (by decide)) (by decide)
    let rawFull:=texActualSelectedFullStartupRawTable X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive
      X.B.hB X.B.hd X.B.hr hs X.B.hinner
      (texFixedActualOriginalPrepared116Material X.A.ha X.A.hA X.C.pPositive X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr hs X.B.hinner) blocks K
    let oldFull:=texActualSelectedOuterStartupTable X.C.hPositive rawFull
    let allocatorStop:=texActualSelectedCompleteFixedAllocatorStopChoiceMaterial k K
    let seed:=texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) parent)
    TexActualRecursiveFrameInputMaterial zero zeroEntry workHigh token first last U V source epochStart parentRow s K SB
      A1 Bp parent parentEntry parentOrdinal parentCursor ownsA ownsB writesA writesB →
    (∀z,ownsA z→A1≤z∧z<A1+Int.ofNat (K*L)) →
    (∀z,ownsB z→Bp≤z∧z<Bp+Int.ofNat (SB*L)) →
    (∀ t row,t<s → ∀ (Ac Bchild:Int)(c:Configuration Q A B)(lg:TexActualVirtualRecordMaterial k g)
      (virtual:Fin 1)(o co cur:Nat)(lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))),
      TexActualRecursiveFrameInputMaterial zero zeroEntry workHigh token first last U V source epochStart row t K SB
        Ac Bchild c lg o cur ownsA ownsB writesA writesB →
      (∀ i≤4*2^t,recordEnd (c.tapeB (Bchild+Int.ofNat t+Int.ofNat i))=(if i=4*2^t then (1:Fin 2) else 0)) →
      (∀ i≤4*2^t,recordLeft (c.tapeB (Bchild+Int.ofNat t+Int.ofNat i))=decide (i=0)) →
      TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read markedRead token first last permanentA stationaryB recordLeft
        epochStart price row t K SB Ac Bchild c lg virtual o co cur lat ownsA ownsB) →
    ∀ observed:Nat,
    (∀ t<observed,(run oldFull seed t).state≠allocatorStop) →
    (run oldFull seed observed).state=allocatorStop →
    let allocated:=run oldFull seed observed
    let origin:=texActualNonrootPhysicalWrap (u:=10*B^5+1) parent (0:Fin 1) parentOrdinal coin parentCursor latch
    let headerObserve:=fun w:Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inr y)=>some (token y,first y,last y)
      | _=>none
    let fence:=fun z:State=>
      ((ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))∧
        A1≤z.work.header.heads 0∧z.work.header.heads 0<A1+Int.ofNat (K*L)∧
        Bp≤z.work.header.heads 1∧z.work.header.heads 1<Bp+Int.ofNat (SB*L))∧
      (∀ i<s,headerObserve (z.work.tape (1,Bp+Int.ofNat i))=headerObserve (origin.work.tape (1,Bp+Int.ofNat i)))∧
      (∀ j0,permanentA (z.work.tape (0,j0))=permanentA (origin.work.tape (0,j0)))
    let word:=fun w=>texSharedWindowLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E (stationarySlotOld gr w)
    let pRead:=fun w l=>(word w l).1
    let pMarked:=fun w l=>(word w l).2
    let physicalChart:=TexActualLatePhysicalChartMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.C.hPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hr
      (lift (texActualR6CoreModeMaterial 0 W 4 ⟨0,by change 0<10; decide⟩)) returned allocated A1 maxA Bp Bc B0 ALo s e K m u
    let wrap:=fun (x:Packet)=>texActualLateFramePacketWrapMaterial (u:=10*B^5+1) x
    let edge:=fun j (x y:XState) (d:Datum)=>
      TexActualCausalParentPhysicalEdgeMaterial P source coins stationaryB (Bp+Int.ofNat s) L fence
        (TexActualWrappedFrameAtReturned returned A1 Bp) read markedRead epochStart price e parentRow slots j x y d
    let terminal:=fun (x:XState)=>∃ p:Packet,
      x=(wrap p,p.logical) ∧ (p.cfg.state=returned ∧ p.cfg.headA=A1 ∧ p.cfg.headB=Bp) ∧
      TexActualVirtualStationaryColumns L read markedRead (fun i=>p.cfg.tapeB (Bp+Int.ofNat s+Int.ofNat i.val)) parentEntry p.logical ∧
      (∀ i≤4*L,(match (wrap p).work.tape (1,Bp+Int.ofNat s+Int.ofNat i) with
        | some (.inr w)=>some (recordLeft w)
        | _=>none)=some (decide (i=0)))
    ∀ (firstCfg:Configuration Q A B) (firstCoin:Nat) (firstLatch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
      (firstLogical:TexActualVirtualRecordMaterial k g) (reverse:Fin k→Bool) (used:Fin k→Nat) (trail:Fin k→Int)
      (firstDatum:Datum),
    let firstState: XState:=(texActualNonrootPhysicalWrap (u:=10*B^5+1) firstCfg (0:Fin 1) (parentOrdinal+m) firstCoin (parentCursor+m) firstLatch,firstLogical)
    let Live:=TexActualSelectedCompleteFixedMovingLiveRelationMaterial X hk K s source A1 Bp parentEntry parentOrdinal parentCursor firstLogical.head
      reverse used trail allocated.tapeA firstCfg.tapeB fence
    let Succeed:=fun j x=>j=slots∧terminal x
    let Failed:=fun j (x:XState)=>j<slots∧TexOriginalPhysicalNodeGap source epochStart s parentRow ∧
      ∃ initial:Packet,x=(wrap initial,initial.logical) ∧
        TexActualLateStationCausalInvariantMaterial (uUnit:=10*B^5+1) source parentCursor parentOrdinal L m j
          (Bp+Int.ofNat s) pRead pMarked stationaryB recordLeft origin parentEntry fence physicalChart initial
    edge 0 (origin,parentEntry) firstState firstDatum →
    bill firstDatum≤(startupConstant+firstBill)*L →
    (∀ l,parentEntry.head l-Int.ofNat m≤firstLogical.head l∧firstLogical.head l≤parentEntry.head l+Int.ofNat m) →
    (∀l,used l≤m) →
    (∀i≤4*L,recordLeft (firstCfg.tapeB (Bp+Int.ofNat s+Int.ofNat i))=decide (i=0)) →
    (∀l,(if reverse l then -Int.ofNat (used l) else Int.ofNat (used l))=firstLogical.head l-parentEntry.head l) →
    (∀ i<s,(texChildHeaderPackedWriter X.B.hd).last (unitRulerOld X.B.hr (stationarySlotOld gr (firstCfg.tapeB (Bp+Int.ofNat i))))=decide (i+1=s)) →
    (∀ i<e,let w:=texFixedSecondFirstShortShelf X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld gr (firstCfg.tapeB (Bp+Int.ofNat i)));
      unaryShortShelfActive X.B.hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e)) →
    Live 1 firstState →
    ∀ j,0<j→j≤slots→∀ x,Live j x→j<slots ∧
      ∃ y d,edge j x y d ∧
        (Live (j+1) y→bill d≤movingBill*m) ∧
        (Succeed (j+1) y→bill d≤movingBill*m+endingBill*L) ∧
        (Failed (j+1) y→bill d≤(movingBill+endingBill+lateBill)*L) ∧
        (Live (j+1) y∨Succeed (j+1) y∨Failed (j+1) y)
 :=by
  intro _a0 _b00 _A0 _B00 _W00 _pos0 _close0 _Q0 parent
    a b0 A B W pos close Q S P gr rawCodec rawBase U V read markedRead token first last recordLeft recordEnd lift returned zero zeroEntry workHigh permanentA stationaryB
    State Packet Datum L e m u blocks SB slots price firstBill movingBill endingBill lateBill bill XState B0 Bc ALo maxA maxB hs rawFull oldFull allocatorStop seed
    input insideA insideB ih observed _earlier _hit allocated originState headerObserve fence word pRead pMarked physicalChart wrap edge terminal
    firstCfg firstCoin firstLatch firstLogical reverse used trail firstDatum firstState Live Succeed Failed
    firstEdge _firstBillCap radius usedCap _left signed header shelf _firstLive j jPos _jLe x live
  have decomp:∃ n:Nat,j=1+n:=⟨j-1,by omega⟩
  obtain ⟨n,rfl⟩:=decomp
  obtain ⟨jPos,jBound,currentFence,priorRun,c,co,lat,wrapEq,history⟩:=live
  let jSlot:=1+n
  let D0:=Bp+Int.ofNat s
  let W0:=D0+Int.ofNat (4*L+1)
  let Bc0:=W0+Int.ofNat ((blocks+2)*m)
  let B00:=W0+Int.ofNat ((blocks+1)*m-1)
  let ALo0:=Bc0-2-Int.ofNat (u-1)
  let center:=texActualMovingCenterAtMaterial firstLogical.head reverse used n
  let ordinal:=parentOrdinal+jSlot*m
  let cursor:=parentCursor+jSlot*m
  let refCfg:=phaseSpliceView c.state allocated
  have slotsEq:2^u=slots:=(texActualPhysicalShortScaleMatchesScheduleMaterial s).2.2
  have bound:jSlot<slots:=by rw [←slotsEq]; exact jBound
  have nEq:jSlot-1=n:=by dsimp only [jSlot]; omega
  have idxEq:(if decide (jSlot+1<2^u) then texActualR6MovingSaverModeMaterial 0 W else texActualR6MovingIncomingModeMaterial 0 W)=
      (if jSlot+1=2^u then texActualR6MovingIncomingModeMaterial 0 W else texActualR6MovingSaverModeMaterial 0 W):=by
    by_cases h:jSlot+1=2^u
    · simp [h]
    · have lt:jSlot+1<2^u:=lt_of_le_of_ne (Nat.succ_le_of_lt jBound) h
      simp [h,lt]
  have modeEq:=congrArg lift idxEq
  have reachedHistory:TexActualMovingLiveHistoryFullReferenceMaterial X.A.ha0 X.C.pPositive X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank
      (lift (if decide (jSlot+1<2^u) then texActualR6MovingSaverModeMaterial 0 W else texActualR6MovingIncomingModeMaterial 0 W))
      A1 Bp D0 W0 Bc0 B00 ALo0 K L m u e n parentEntry x.2 firstLogical.head reverse used trail allocated.tapeA firstCfg.tapeB c:=by
    rw [modeEq,←nEq]
    exact history
  have common:=texActualSelectedCompleteFixedMovingReturnedPrefixFromLiveMaterial X hk K source coins
    s epochStart parentRow price parentOrdinal co parentCursor lat n positive room A1 Bp
    parentEntry x.2 firstLogical.head reverse used trail ownsA ownsB writesA writesB parent c allocated.tapeA firstCfg.tapeB ih input reachedHistory
  obtain ⟨pack,preBill,stage,retOff,retLow,retHome,retB,retRawHome,retLeft,retLastLeft,callerOne⟩:=common
  change TexActualMovingReturnedPhysicalStageMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive
    X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank
    (if jSlot+1=2^u then lift (texActualR6MovingLastEntryMaterial 0 W rfl)
      else lift (texActualR6MovingFitModeMaterial 0 W rfl ⟨0,Nat.mul_pos (by decide:0<90) (Nat.succ_pos (k-1))⟩))
    (decide (jSlot+1<2^u)) (A1+Int.ofNat (jSlot*(K*m))) W0 Bc0 B00 ALo0 m u e jSlot K pack.returnPaid center reverse used pack.logicalOut c pack.resumed pack.out at stage
  have xEq:x=(texActualNonrootPhysicalWrap (u:=10*B^5+1) c (0:Fin 1) ordinal co cursor lat,x.2):=
    Prod.ext wrapEq rfl
  have frameFence:fence (texActualNonrootPhysicalWrap (u:=10*B^5+1) c (0:Fin 1) ordinal co cursor lat):=by
    rw [←wrapEq]
    exact currentFence
  have refStation:∀i≤4*L,stationaryB (some (.inr (firstCfg.tapeB (D0+Int.ofNat i))))=stationaryB (originState.work.tape (1,D0+Int.ofNat i)):=firstEdge.2.2.2.2.2.2
  have aRect:=input.2.2.2.2.2.2.2.1
  have bRect:=input.2.2.2.2.2.2.2.2
  refine ⟨bound,?_⟩
  by_cases more:jSlot+1<2^u
  · have hOrd:decide (jSlot+1<2^u)=true:=decide_eq_true more
    have hNot:jSlot+1≠2^u:=Nat.ne_of_lt more
    have passHistory:=reachedHistory
    rw [hOrd] at passHistory
    rw [ite_eq_right hNot,hOrd] at stage
    obtain ⟨priorHead,pInlet⟩:=passHistory.inlet
    have oldFit:=texActualMovingHeadTubeFromPhysicalIndexMaterial center x.2.head reverse priorHead m pInlet.headBound pInlet.headValue
    have detector:=texActualSelectedCompleteFixedMovingDetectorFromReturnedStageMaterial X hk K source coins s jSlot positive room jBound A1 Bp
      used center reverse x.2 pack.logicalOut cursor pack.semanticRows pack.actual pack.ord pack.co pack.cur pack.lat ownsA ownsB writesA writesB
      c pack.resumed pack.out pack.returnPaid stage usedCap oldFit aRect bRect
    obtain ⟨head,headCap,marks,criterion,signedWindow,savedOut,right,wholeLeft,wall,savedLeft,_fitReplay,_fitMode,_fitWork,_fitVisits,_fitCap,failedIff,fitChart⟩:=detector
    by_cases passed:texOriginalActualFitPrefixFailed m used head k=false
    · rw [passed] at fitChart
      have actual:=texActualSelectedCompleteFixedMovingPassingEdgeFromActualReturnMaterial X hk K source coins
        s epochStart parentRow price parentOrdinal co parentCursor lat n positive room more A1 Bp parentEntry x.2 firstLogical.head reverse used trail
        ownsA ownsB writesA writesB parent c coin latch refCfg firstCfg.tapeB input insideA insideB frameFence priorRun passHistory
        pack preBill stage.paidCap callerOne retB stage retOff retLow retHome retRawHome retLeft
        head passed headCap marks criterion signedWindow savedOut right wall wholeLeft savedLeft fitChart
      obtain ⟨y,d,physical,paid,nextLive⟩:=actual
      refine ⟨y,d,?_,(fun _=>paid),?_,?_,Or.inl nextLive⟩
      · rw [xEq]
        exact physical
      · intro _
        change d.prePaid+2+d.postPaid≤movingBill*m+endingBill*L
        exact paid.trans (Nat.le_add_right _ _)
      · intro _
        have mLe:m≤L:=by
          change 2^texShortExponent s≤2^s
          exact Nat.pow_le_pow_right (by decide:0<2) (by rw [(texActualPhysicalShortScaleMatchesScheduleMaterial s).2.1]; omega)
        exact paid.trans ((Nat.mul_le_mul_left movingBill mLe).trans (Nat.mul_le_mul_right L (by omega)))
    · have failed:texOriginalActualFitPrefixFailed m used head k=true:=(Bool.eq_false_or_eq_true (texOriginalActualFitPrefixFailed m used head k)).resolve_right passed

      have failure:∃ l:Fin k,¬(texActualSignedShiftedCenterMaterial center reverse used l-Int.ofNat m≤pack.logicalOut.head l∧
        pack.logicalOut.head l≤texActualSignedShiftedCenterMaterial center reverse used l+Int.ofNat m):=by
        obtain ⟨l,bad⟩:=failedIff.mp failed
        exact ⟨l,fun good=>bad ((criterion l).mpr good)⟩
      have beforeActual:=priorRun
      obtain ⟨priorRows,priorActual⟩:=beforeActual
      have moreSlots:jSlot+1<arity s:=by
        change jSlot+1<slots
        rw [←slotsEq]
        exact more
      have gap:=texActualMovingFailedGapFromMeasuredLiveDetectorMaterial source epochStart s parentRow jSlot parentCursor positive
        (by dsimp only [jSlot]; omega) moreSlots parentEntry firstLogical x.2 pack.logicalOut reverse used head
        firstDatum.reports priorRows pack.semanticRows input.2.2.2.2.1 firstEdge.2.1 priorActual pack.actual signed failed
        (by simpa only [nEq] using criterion)
      have failureEdge:=texActualSelectedCompleteFixedMovingFailedEdgeFromActualReturnMaterial X hk K source coins
        s epochStart parentRow price parentOrdinal co parentCursor lat n positive room more A1 Bp parentEntry x.2 firstLogical.head reverse used trail
        ownsA ownsB writesA writesB parent c coin latch refCfg firstCfg.tapeB input insideA insideB frameFence priorRun reachedHistory
        pack preBill stage.paidCap callerOne retB refStation usedCap radius oldFit failure aRect bRect stage retOff retRawHome retLeft header shelf
      obtain ⟨finalPacket,d,physical,paid,nextInvariant⟩:=failureEdge
      let y:XState:=(wrap finalPacket,finalPacket.logical)
      have width:2^u*m=L:=by
        change 2^texShortScale s*2^texShortExponent s=2^s
        rw [(texActualPhysicalShortScaleMatchesScheduleMaterial s).2.2,(texActualPhysicalShortScaleMatchesScheduleMaterial s).2.1]
        exact (texActualStrictChildScaleAndDateMaterial s parentRow jSlot epochStart positive).2.2.1
      have tileWidth:(2^u)*(K*m)=K*L:=by
        calc
          (2^u)*(K*m)=K*(2^u*m):=by ac_rfl
          _=K*L:=congrArg (fun v:Nat=>K*v) width
      have maxEq:A1+Int.ofNat ((2^u)*(K*m)-1)=maxA:=by
        rw [tileWidth]
        change A1+Int.ofNat (K*L-1)=A1+Int.ofNat (K*L)-1
        have posKL:0<K*L:=Nat.mul_pos (by omega) (Nat.two_pow_pos s)
        have h:1≤K*L:=by omega
        have cast:Int.ofNat (K*L-1)=Int.ofNat (K*L)-1:=Int.ofNat_sub h
        calc
          A1+Int.ofNat (K*L-1)=A1+(Int.ofNat (K*L)-1):=congrArg (fun t:Int=>A1+t) cast
          _=A1+Int.ofNat (K*L)-1:=(Int.add_sub_assoc _ _ _).symm
      have bcEq:Bc0=Bc:=by
        change Bp+Int.ofNat s+Int.ofNat (4*L+1)+Int.ofNat ((blocks+2)*m)=Bp+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
        have cast:Int.ofNat (4*L+1+(blocks+2)*m)=Int.ofNat (4*L+1)+Int.ofNat ((blocks+2)*m):=(Int.ofNat_add_ofNat _ _).symm
        calc
          _=Bp+Int.ofNat s+(Int.ofNat (4*L+1)+Int.ofNat ((blocks+2)*m)):=Int.add_assoc _ _ _
          _=_:=congrArg (fun t:Int=>Bp+Int.ofNat s+t) cast.symm
      have b0Eq:B00=B0:=by
        change Bp+Int.ofNat s+Int.ofNat (4*L+1)+Int.ofNat ((blocks+1)*m-1)=Bp+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))
        have cast:Int.ofNat (4*L+1+((blocks+1)*m-1))=Int.ofNat (4*L+1)+Int.ofNat ((blocks+1)*m-1):=(Int.ofNat_add_ofNat _ _).symm
        calc
          _=Bp+Int.ofNat s+(Int.ofNat (4*L+1)+Int.ofNat ((blocks+1)*m-1)):=Int.add_assoc _ _ _
          _=_:=congrArg (fun t:Int=>Bp+Int.ofNat s+t) cast.symm
      have aloEq:ALo0=ALo:=congrArg (fun z:Int=>z-2-Int.ofNat (u-1)) bcEq
      obtain ⟨curEq,ordEq,prefixActual,rawColumns,nextFence,nextStation,nextLeft,nextPhysical⟩:=nextInvariant
      have chartNow:physicalChart (jSlot+1) finalPacket.cfg:=by
        have q:TexActualLatePhysicalChartMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.C.hPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hr
          (lift (texActualR6CoreModeMaterial 0 W 4 ⟨0,by change 0<10; decide⟩)) returned refCfg A1
          (A1+Int.ofNat ((2^u)*(K*m)-1)) Bp Bc0 B00 ALo0 s e K m u (jSlot+1) finalPacket.cfg:=nextPhysical
        rw [maxEq,bcEq,b0Eq,aloEq] at q
        rcases q with active|done
        · obtain ⟨idx,mode,headA,headB,count,low,rest⟩:=active
          have refTape(z:Int):refCfg.tapeA z=allocated.tapeA z:=rfl
          have lowActual:∀ z,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive (finalPacket.cfg.tapeA z)))=
              rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive (allocated.tapeA z))):=fun z=>
            (low z).trans (congrArg (fun w:Fin A=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive w))) (refTape z))
          exact Or.inl ⟨idx,mode,headA,headB,count,lowActual,rest⟩
        · exact Or.inr done
      have actualInvariant:TexActualLateStationCausalInvariantMaterial (uUnit:=10*B^5+1)
          source parentCursor parentOrdinal L m (jSlot+1) D0 pRead pMarked stationaryB recordLeft originState parentEntry fence physicalChart finalPacket:=
        ⟨curEq,ordEq,prefixActual,rawColumns,nextFence,nextStation,nextLeft,chartNow⟩
      have lateMode:finalPacket.cfg.state=lift (texActualR6CoreModeMaterial 0 W 4 ⟨0,by change 0<10; decide⟩):=by
        rcases chartNow with late|done
        · exact late.2.1
        · exact False.elim ((Nat.ne_of_lt more) done.1)
      have noLive:¬Live (jSlot+1) y:=by
        intro h
        have sep:=texActualSelectedCompleteFixedMovingLiveDisjointStopModesMaterial X hk K s source A1 Bp parentEntry parentOrdinal parentCursor
          firstLogical.head reverse used trail allocated.tapeA firstCfg.tapeB fence (jSlot+1) y h
        exact sep.2 finalPacket.cfg finalPacket.ctrl finalPacket.ordinal finalPacket.coin finalPacket.cursor finalPacket.latch rfl (Or.inl lateMode)
      have noSuccess:¬Succeed (jSlot+1) y:=fun h=> (Nat.ne_of_lt moreSlots) h.1
      have stopped:Failed (jSlot+1) y:=⟨moreSlots,gap,finalPacket,rfl,actualInvariant⟩
      refine ⟨y,d,?_,(fun h=>(noLive h).elim),(fun h=>(noSuccess h).elim),(fun _=>paid),Or.inr (Or.inr stopped)⟩
      rw [xEq]
      exact physical

  · have lastSlot:jSlot+1=2^u:=Nat.le_antisymm (Nat.succ_le_of_lt jBound) (Nat.le_of_not_gt more)
    have hOrd:decide (jSlot+1<2^u)=false:=decide_eq_false more
    rw [ite_eq_left lastSlot,hOrd] at stage
    have lastEdge:=texActualSelectedCompleteFixedMovingLastEdgeFromActualReturnMaterial X hk K source coins
      s epochStart parentRow price parentOrdinal co parentCursor lat n positive room lastSlot A1 Bp parentEntry x.2 firstLogical.head reverse used trail
      ownsA ownsB writesA writesB parent c coin latch refCfg firstCfg.tapeB input insideA insideB frameFence priorRun reachedHistory
      pack preBill stage.paidCap callerOne retB refStation usedCap radius aRect bRect stage retOff retRawHome (retLastLeft hOrd)
    obtain ⟨finalPacket,d,physical,paid,modeHomes,columns,leftChart⟩:=lastEdge
    let y:XState:=(wrap finalPacket,finalPacket.logical)
    have lastIndex:jSlot+1=slots:=lastSlot.trans slotsEq
    have reachedTerminal:terminal y:=by
      refine ⟨finalPacket,rfl,modeHomes,columns,?_⟩
      intro i hi
      change some (recordLeft (finalPacket.cfg.tapeB (D0+Int.ofNat i)))=some (decide (i=0))
      exact congrArg some (leftChart i hi)
    have succeeded:Succeed (jSlot+1) y:=⟨lastIndex,reachedTerminal⟩
    have noLive:¬Live (jSlot+1) y:=by
      intro h
      have sep:=texActualSelectedCompleteFixedMovingLiveDisjointStopModesMaterial X hk K s source A1 Bp parentEntry parentOrdinal parentCursor
        firstLogical.head reverse used trail allocated.tapeA firstCfg.tapeB fence (jSlot+1) y h
      exact (Nat.ne_of_lt sep.1) lastIndex
    have noFailed:¬Failed (jSlot+1) y:=fun h=>(Nat.ne_of_lt h.1) lastIndex
    refine ⟨y,d,?_,(fun h=>(noLive h).elim),(fun _=>paid),(fun h=>(noFailed h).elim),Or.inr (Or.inl succeeded)⟩
    rw [xEq]
    exact physical

end TwoTapes.Physical.Preparation
