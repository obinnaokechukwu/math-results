module
public import WindowTexActualSelectedCompleteFixedLateSuffixFromAttainedStationMaterial
public import WindowTexActualSelectedCompleteFixedParentEndpointFromAttainedPathsMaterial
public import WindowTexActualSelectedStrictChildInputFromReachedColumnsMaterial
public import WindowTexActualCausalParentPhysicalQuietPatchMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Exact selected parent closure: the actual attained moving prefix either already returned, or its true measured failure reached a concrete late station. Execute the latter native fixed suffix from that station, with one smaller enriched IH, and close the same physical parent. No future late path premise. -/
theorem texActualSelectedCompleteFixedParentEndpointFromAttainedStopMaterial {k g K:Nat}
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
    ∀ (parent:Configuration Q A B),
    TexActualRecursiveFrameInputMaterial zero zeroEntry workHigh token first last U V source epochStart parentRow s K SB
      A1 Bp parent parentEntry parentOrdinal parentCursor ownsA ownsB writesA writesB →
    (∀ z,ownsA z→A1≤z∧z<A1+Int.ofNat (K*L)) →
    (∀ z,ownsB z→Bp≤z∧z<Bp+Int.ofNat (SB*L)) →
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
    ∀ (cut:Nat) (failed:Bool) (before:Nat→XState) (firstData:Nat→Datum),
    0<cut → cut≤slots → before 0=(origin,parentEntry) →
    (∀ j<cut,edge j (before j) (before (j+1)) (firstData j)) →
    bill (firstData 0)≤(startupConstant+firstBill)*L →
    (∀ j,0<j→j<cut→bill (firstData j)≤
      if failed then (movingBill+endingBill+lateBill)*L
      else movingBill*m+(if j+1=slots then endingBill*L else 0)) →
    ((failed=false ∧ cut=slots ∧ terminal (before cut)) ∨
      (failed=true ∧ TexOriginalPhysicalNodeGap source epochStart s parentRow ∧
        ∃ initial:Packet,before cut=(wrap initial,initial.logical) ∧
          TexActualLateStationCausalInvariantMaterial (uUnit:=10*B^5+1) source parentCursor parentOrdinal L m cut
            (Bp+Int.ofNat s) pRead pMarked stationaryB recordLeft origin parentEntry fence physicalChart initial)) →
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
    parent parentInput insideParentA insideParentB seed observed firstOld hitOld allocated origin headerObserve fence word pRead pMarked physicalChart wrap edge terminal
    cut failed before firstData cutPos cutLe originEq firstEdges firstBound prefixBill stopped ih
  have eEq:e=s-decrement s:=(texActualPhysicalShortScaleMatchesScheduleMaterial s).2.1
  have arityEq:2^u=slots:=(texActualPhysicalShortScaleMatchesScheduleMaterial s).2.2
  let parentEdge:=fun j (x y:XState) (d:Datum)=>
    TexActualCausalParentPhysicalEdgeMaterial P source coins stationaryB (Bp+Int.ofNat s) L fence
      (TexActualWrappedFrameAtReturned returned A1 Bp) read markedRead epochStart price (s-decrement s) parentRow slots j x y d
  have nativeBefore:∀ j<cut,parentEdge j (before j) (before (j+1)) (firstData j):=by
    intro j hj
    have h:=firstEdges j hj
    change TexActualCausalParentPhysicalEdgeMaterial P source coins stationaryB (Bp+Int.ofNat s) L fence
      (TexActualWrappedFrameAtReturned returned A1 Bp) read markedRead epochStart price e parentRow slots j
        (before j) (before (j+1)) (firstData j) at h
    rw [eEq] at h
    exact h
  have nativePrefix:∀ j,0<j→j<cut→bill (firstData j)≤
      if failed then (movingBill+endingBill+lateBill)*L
      else movingBill*(2^(s-decrement s))+(if j+1=slots then endingBill*L else 0):=by
    intro j hj hc
    have h:=prefixBill j hj hc
    change bill (firstData j)≤if failed then (movingBill+endingBill+lateBill)*L else movingBill*2^e+(if j+1=slots then endingBill*L else 0) at h
    rw [eEq] at h
    exact h
  have branch:((failed=false ∧ cut=slots ∧ terminal (before cut)) ∨
      (failed=true ∧ TexOriginalPhysicalNodeGap source epochStart s parentRow ∧
        ∃ (after:Nat→XState)(lastData:Nat→Datum),
          after 0=before cut ∧
          (∀ j<slots-cut,parentEdge (cut+j) (after j) (after (j+1)) (lastData j)) ∧
          (∀ j<slots-cut,bill (lastData j)≤lateBill*L) ∧ terminal (after (slots-cut)))):=by
    rcases stopped with success|failure
    · exact Or.inl success
    · obtain ⟨isFailed,gap,initial,atStation,stationInv⟩:=failure
      have indexBound:cut≤2^u:=arityEq.symm ▸ cutLe
      have completed:=texActualSelectedCompleteFixedLateSuffixFromAttainedStationMaterial X hk source coins s epochStart parentRow price positive room A1 Bp
        parentEntry parentOrdinal coin parentCursor latch ownsA ownsB writesA writesB parent parentInput insideParentA insideParentB observed firstOld hitOld
        cut initial cutPos indexBound stationInv ih
      obtain ⟨path,data,at0,_,edges,_,done⟩:=completed
      let after:=fun j=>(wrap (path j),(path j).logical)
      have countEq:2^u-cut=slots-cut:=congrArg (fun n:Nat=>n-cut) arityEq
      have terminalAt:terminal (after (slots-cut)):=by
        rw [←countEq]
        exact ⟨path (2^u-cut),rfl,done⟩
      refine Or.inr ⟨isFailed,gap,after,data,?_,?_,?_,terminalAt⟩
      · change (wrap (path 0),(path 0).logical)=before cut
        rw [at0,atStation]
      · intro j hj
        have inRange:j<2^u-cut:=by rw [countEq]; exact hj
        have h:=(edges j inRange).1
        change TexActualCausalParentPhysicalEdgeMaterial P source coins stationaryB (Bp+Int.ofNat s) L fence
          (TexActualWrappedFrameAtReturned returned A1 Bp) read markedRead epochStart price e parentRow (2^u) (cut+j)
          (after j) (after (j+1)) (data j) at h
        rw [eEq,arityEq] at h
        exact h
      · intro j hj
        have inRange:j<2^u-cut:=by rw [countEq]; exact hj
        exact (edges j inRange).2.2
  exact texActualSelectedCompleteFixedParentEndpointFromAttainedPathsMaterial X hk source coins s epochStart parentRow startupConstant positive A1 Bp
    parentEntry parentOrdinal coin parentCursor latch ownsA ownsB writesA writesB parent cut failed before firstData parentInput
    cutPos cutLe originEq nativeBefore firstBound nativePrefix branch

end TwoTapes.Physical.Preparation
