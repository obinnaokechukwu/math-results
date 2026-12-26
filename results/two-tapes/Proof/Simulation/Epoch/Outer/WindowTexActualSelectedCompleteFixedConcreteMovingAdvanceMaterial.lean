module
public import WindowTexActualSelectedCompleteFixedParentEndpointFromMovingAdvanceMaterial
public import WindowTexActualSelectedCompleteFixedMovingLiveRelationMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

def TexActualSelectedCompleteFixedConcreteMovingAdvanceMaterial {k g K:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (s epochStart parentRow startupConstant:Nat) (_positive:0<s) (_room:8≤K) (A1 Bp:Int)
    (parentEntry:TexActualVirtualRecordMaterial k g) (parentOrdinal coin parentCursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB _writesA _writesB:Int→Prop):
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
    ∀ (_parent:Configuration Q A B),Prop :=
  fun parent =>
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
    let _recordEnd:=fun w:Fin B=>stationaryTaggedSlotLast (texHeaderBody X.B.hd (unitRulerOld X.B.hr (stationarySlotOld gr w)))
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let returned:=lift (texActualR6ReturnedModeMaterial 0 W)
    let _zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let _zeroEntry:=lift (texActualR6PreparedModeMaterial 0 W)
    let _workHigh:=fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead X.A.ha X.A.hA X.C.pPositive (stationarySlotOld (by decide:0<2) w)))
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

end TwoTapes.Physical.Preparation
