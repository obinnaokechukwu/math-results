module
public import WindowTexActualSelectedCompleteFixedConcreteMovingAdvanceMaterial
public import WindowTexActualSelectedCompleteFixedFirstLiveDriverSeedFromTimelineMaterial
public import WindowTexActualSelectedCompleteFixedThroughFirstMovingDecisionAndSlicesTimelineRawMaterial
public import WindowTexActualSelectedCompleteFixedParentEndpointFromMovingAdvanceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

theorem texActualSelectedCompleteFixedPositiveParentFromConcreteMovingAdvanceMaterial {k g K:Nat}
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
    let _Packet:=TexActualLateFramePacketMaterial Q 1 A B k g
    let Datum:=TexActualCausalFrameSlotDatumMaterial (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) (Fin k→Fin g)
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let u:=texShortScale s
    let blocks:=k+10
    let SB:=blocks+15
    let _slots:=arity s
    let price:=texOriginalActualFixedGlobalPrice k K blocks startupConstant
    let _firstBill:=7*K+8*blocks+166+48*k+k*(7*K+190+2*(blocks+2)+2*k)
    let _movingBill:=8*blocks+3*K+122+k*(221+2*blocks+4*k)
    let _endingBill:=5*blocks+4*K+86+k*(102+3*K+2*k)
    let _lateBill:=5*K+150+6*(blocks+2)+56*k
    let _bill:=fun (d:Datum)=>d.prePaid+2+d.postPaid
    let _XState:=State×TexActualVirtualRecordMaterial k g
    let _B0:=Bp+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let Bc:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let _ALo:=Bc-2-Int.ofNat (u-1)
    let _maxA:=A1+Int.ofNat (K*L)-1
    let _maxB:=Bc-2
    let hs:0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b0)):=Nat.mul_pos (Nat.mul_pos X.B.hb (by decide)) (by decide)
    let rawFull:=texActualSelectedFullStartupRawTable X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive
      X.B.hB X.B.hd X.B.hr hs X.B.hinner
      (texFixedActualOriginalPrepared116Material X.A.ha X.A.hA X.C.pPositive X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr hs X.B.hinner) blocks K
    let _oldFull:=texActualSelectedOuterStartupTable X.C.hPositive rawFull
    let _allocatorStop:=texActualSelectedCompleteFixedAllocatorStopChoiceMaterial k K
    ∀ (parent:Configuration Q A B),
    TexActualRecursiveFrameInputMaterial zero zeroEntry workHigh token first last U V source epochStart parentRow s K SB
      A1 Bp parent parentEntry parentOrdinal parentCursor ownsA ownsB writesA writesB →
    (∀ z,ownsA z→A1≤z∧z<A1+Int.ofNat (K*L)) →
    (∀ z,ownsB z→Bp≤z∧z<Bp+Int.ofNat (SB*L)) →
    (4*(k+10)+2*K+115≤startupConstant) →
    (∀ i≤4*L,recordEnd (parent.tapeB (Bp+Int.ofNat s+Int.ofNat i))=(if i=4*L then (1:Fin 2) else 0)) →
    (∀ i≤4*L,recordLeft (parent.tapeB (Bp+Int.ofNat s+Int.ofNat i))=decide (i=0)) →
    TexActualSelectedCompleteFixedConcreteMovingAdvanceMaterial (K:=K) X hk source coins s epochStart parentRow startupConstant positive room A1 Bp
      parentEntry parentOrdinal coin parentCursor latch ownsA ownsB writesA writesB parent →
    (∀ t row,t<s → ∀ (Ac Bchild:Int)(c:Configuration Q A B)(lg:TexActualVirtualRecordMaterial k g)
      (virtual:Fin 1)(o co cur:Nat)(lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))),
      TexActualRecursiveFrameInputMaterial zero zeroEntry workHigh token first last U V source epochStart row t K SB
        Ac Bchild c lg o cur ownsA ownsB writesA writesB →
      (∀ i≤4*2^t,recordEnd (c.tapeB (Bchild+Int.ofNat t+Int.ofNat i))=(if i=4*2^t then (1:Fin 2) else 0)) →
      (∀ i≤4*2^t,recordLeft (c.tapeB (Bchild+Int.ofNat t+Int.ofNat i))=decide (i=0)) →
      TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read markedRead token first last permanentA stationaryB recordLeft
        epochStart price row t K SB Ac Bchild c lg virtual o co cur lat ownsA ownsB) →
    TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read markedRead token first last permanentA stationaryB recordLeft
      epochStart price parentRow s K SB A1 Bp parent parentEntry (0:Fin 1) parentOrdinal coin parentCursor latch ownsA ownsB :=by
  intro a b0 A B W pos close Q S P gr rawCodec rawBase U V read markedRead token first last recordLeft recordEnd lift returned zero zeroEntry workHigh permanentA stationaryB
    State Packet Datum L e m u blocks SB slots price firstBill movingBill endingBill lateBill bill XState B0 Bc ALo maxA maxB hs rawFull oldFull allocatorStop
    parent parentInput insideA insideB startupRoom parentEnd parentLeft producer ih
  have acquired:=texActualSelectedCompleteFixedThroughFirstMovingDecisionAndSlicesTimelineRawMaterial (K:=K) X hk source coins s epochStart parentRow price positive room A1 Bp
    parentEntry parentOrdinal coin parentCursor latch permanentA ownsA ownsB writesA writesB parent ih parentInput parentEnd parentLeft
  have actualSeed:=texActualSelectedCompleteFixedFirstLiveDriverSeedFromTimelineMaterial (K:=K) X hk source coins s epochStart parentRow startupConstant positive room A1 Bp
    parentEntry parentOrdinal coin parentCursor latch ownsA ownsB writesA writesB parent parentInput insideA insideB startupRoom acquired
  let seed:=texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) parent)
  unfold TexActualSelectedCompleteFixedFirstLiveDriverSeedMaterial at actualSeed
  obtain ⟨observed,c,co,lat,lg,reverse,used,trail,firstDatum,earlier,hit,firstEdge,firstBillCap,radius,usedCap,left,signed,header,shelf,initialLive⟩:=actualSeed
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
  let firstState:XState:=(texActualNonrootPhysicalWrap (u:=10*B^5+1) c (0:Fin 1) (parentOrdinal+m) co (parentCursor+m) lat,lg)
  let Live:=TexActualSelectedCompleteFixedMovingLiveRelationMaterial X hk K s source A1 Bp parentEntry parentOrdinal parentCursor lg.head
    reverse used trail allocated.tapeA c.tapeB fence
  let Succeed:=fun j x=>j=slots∧terminal x
  let Failed:=fun j (x:XState)=>j<slots∧TexOriginalPhysicalNodeGap source epochStart s parentRow ∧
    ∃ initial:Packet,x=(wrap initial,initial.logical) ∧
      TexActualLateStationCausalInvariantMaterial (uUnit:=10*B^5+1) source parentCursor parentOrdinal L m j
        (Bp+Int.ofNat s) pRead pMarked stationaryB recordLeft origin parentEntry fence physicalChart initial
  let M:=fun j x=>Live j x∨Succeed j x∨Failed j x
  let decorated:=fun j (x y:XState) (d:Datum)=>
    edge j x y d ∧
    (j=0→bill d≤(startupConstant+firstBill)*L) ∧
    (0<j→Live j x) ∧
    (0<j→Live (j+1) y→bill d≤movingBill*m) ∧
    (0<j→Succeed (j+1) y→bill d≤movingBill*m+endingBill*L) ∧
    (0<j→Failed (j+1) y→bill d≤(movingBill+endingBill+lateBill)*L)
  have localAdvance:=producer observed earlier hit c co lat lg reverse used trail firstDatum firstEdge firstBillCap radius usedCap left signed header shelf initialLive
  have advance:∀j,0<j→j≤slots→∀x,M j x→
      (Succeed j x∨Failed j x)∨(j<slots∧∃ y d,decorated j x y d∧M (j+1) y):=by
    intro j jPos jLe x inv
    rcases inv with live|stop
    · obtain ⟨lt,y,d,evidence,b1,b2,b3,next⟩:=localAdvance j jPos jLe x live
      exact Or.inr ⟨lt,y,d,⟨evidence,fun h=>False.elim (Nat.ne_of_gt jPos h),fun _=>live,
        fun _=>b1,fun _=>b2,fun _=>b3⟩,next⟩
    · exact Or.inl stop
  have success:∀j,0<j→j≤slots→∀x,Succeed j x→j=slots∧terminal x:=fun _ _ _ _ h=>h
  have fail:∀j,0<j→j≤slots→∀x,Failed j x→TexOriginalPhysicalNodeGap source epochStart s parentRow ∧
      ∃ initial:Packet,x=(wrap initial,initial.logical) ∧
        TexActualLateStationCausalInvariantMaterial (uUnit:=10*B^5+1) source parentCursor parentOrdinal L m j
          (Bp+Int.ofNat s) pRead pMarked stationaryB recordLeft origin parentEntry fence physicalChart initial:=
    fun _ _ _ _ h=>h.2
  exact texActualSelectedCompleteFixedParentEndpointFromMovingAdvanceMaterial X hk source coins s epochStart parentRow startupConstant positive room A1 Bp
    parentEntry parentOrdinal coin parentCursor latch ownsA ownsB writesA writesB parent parentInput insideA insideB observed earlier hit
    M Live Succeed Failed firstState firstDatum firstEdge firstBillCap (Or.inl initialLive) advance success fail ih

end TwoTapes.Physical.Preparation
