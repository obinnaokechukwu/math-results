module
public import WindowTexActualSelectedCompleteFixedParentEndpointFromAttainedStopMaterial
public import WindowTexActualCausalMovingPrefixUntilMeasuredStopMaterial
public import WindowTexActualCausalMovingCutoffTariffMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual selected frame completion from the earned first edge and a local measured moving constructor. The only zero-length quiet step is identity on a genuinely attained stopped packet; every actual detector/ending/failure tick is already charged by its producing moving edge. The causal finite prefix only invokes the constructor at its reached inlet, then dispatches the real selected late suffix if needed. No future path is supplied. -/
theorem texActualSelectedCompleteFixedParentEndpointFromMovingAdvanceMaterial {k g K:Nat}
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
    ∀ (M Live Succeed Failed:Nat→XState→Prop) (firstState:XState) (firstDatum:Datum),
    let decorated:=fun j (x y:XState) (d:Datum)=>
      edge j x y d ∧
      (j=0→bill d≤(startupConstant+firstBill)*L) ∧
      (0<j→Live j x) ∧
      (0<j→Live (j+1) y→bill d≤movingBill*m) ∧
      (0<j→Succeed (j+1) y→bill d≤movingBill*m+endingBill*L) ∧
      (0<j→Failed (j+1) y→bill d≤(movingBill+endingBill+lateBill)*L)
    edge 0 (origin,parentEntry) firstState firstDatum →
    bill firstDatum≤(startupConstant+firstBill)*L →
    M 1 firstState →
    (∀ j,0<j→j≤slots→∀ x,M j x→
      (Succeed j x∨Failed j x) ∨ (j<slots∧∃ y d,decorated j x y d∧M (j+1) y)) →
    (∀ j,0<j→j≤slots→∀ x,Succeed j x→j=slots∧terminal x) →
    (∀ j,0<j→j≤slots→∀ x,Failed j x→TexOriginalPhysicalNodeGap source epochStart s parentRow ∧
      ∃ initial:Packet,x=(wrap initial,initial.logical) ∧
        TexActualLateStationCausalInvariantMaterial (uUnit:=10*B^5+1) source parentCursor parentOrdinal L m j
          (Bp+Int.ofNat s) pRead pMarked stationaryB recordLeft origin parentEntry fence physicalChart initial) →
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
    M Live Succeed Failed firstState firstDatum decorated firstEdge firstBound firstInv advance successReceipt failedReceipt ih
  have shape:=texActualPhysicalShortScaleMatchesScheduleMaterial s
  have slotsPos:0<slots:=by
    change 0<arity s
    rw [←shape.2.2]
    exact Nat.two_pow_pos _
  have mLe:m≤L:=Nat.pow_le_pow_right (by decide:0<2) (by
    change texShortExponent s≤s
    exact Nat.sub_le _ _)
  let Stop:=fun j x=>Succeed j x∨Failed j x
  let Quiet:=fun (_j:Nat) (x y:XState) (_r:Unit)=>x=y
  let Patch:=fun (_j:Nat) (d:Datum) (_r:Unit) (d':Datum)=>d'=d
  have firstDecorated:decorated 0 (origin,parentEntry) firstState firstDatum:=
    ⟨firstEdge,fun _=>firstBound,fun h=>False.elim (Nat.lt_irrefl _ h),fun h=>False.elim (Nat.lt_irrefl _ h),
      fun h=>False.elim (Nat.lt_irrefl _ h),fun h=>False.elim (Nat.lt_irrefl _ h)⟩
  have advanceActual:∀ j,0<j→j≤slots→∀ x,M j x→
      (∃ y retire,Quiet j x y retire∧Stop j y)∨(j<slots∧∃ y d,decorated j x y d∧M (j+1) y):=by
    intro j jPos le x inv
    rcases advance j jPos le x inv with stop|next
    · exact Or.inl ⟨x,(),rfl,stop⟩
    · exact Or.inr next
  have appendActual:∀ j,0<j→∀ p x y d retire,decorated (j-1) p x d→Quiet j x y retire→
      ∃ d',decorated (j-1) p y d'∧Patch (j-1) d retire d':=by
    intro j _pos p x y d retire h eq
    have same:x=y:=eq
    rw [←same]
    exact ⟨d,h,rfl⟩
  have stopped:=texActualCausalMovingPrefixUntilMeasuredStopMaterial slots slotsPos (origin,parentEntry) firstState firstDatum firstDatum
    M Stop decorated Quiet Patch firstDecorated firstInv advanceActual appendActual
  obtain ⟨cut,_oldPath,before,_oldData,firstData,_retire,cutPos,cutLe,_oldOrigin,originEq,_lastInv,_oldEdges,_quiet,stop,_pathHeld,_dataHeld,_patch,edges⟩:=stopped
  have actualEdges:∀ j<cut,edge j (before j) (before (j+1)) (firstData j):=
    fun j hj=>(edges j hj).1
  have sourceLive:∀ j x y d,decorated j x y d→0<j→Live j x:=fun _ _ _ _ h=>h.2.2.1
  have firstPaid:∀ x y d,decorated 0 x y d→bill d≤(startupConstant+firstBill)*L:=fun _ _ _ h=>h.2.1 rfl
  have livePaid:∀ j x y d,decorated j x y d→0<j→Live (j+1) y→bill d≤movingBill*m:=fun _ _ _ _ h=>h.2.2.2.1
  have prev:cut-1+1=cut:=by omega
  rcases stop with succeeded|failed
  · obtain ⟨whole,done⟩:=successReceipt cut cutPos cutLe (before cut) succeeded
    have lastPaid:0<cut-1→bill (firstData (cut-1))≤movingBill*m+endingBill*L:=by
      intro jPos
      have h:=edges (cut-1) (by omega)
      have tag:Succeed (cut-1+1) (before (cut-1+1)):=by rw [prev]; exact succeeded
      exact h.2.2.2.2.1 jPos tag
    have tariff:=texActualCausalMovingCutoffTariffMaterial slots cut L m startupConstant firstBill movingBill endingBill lateBill false Live decorated
      before firstData cutPos cutLe mLe (fun _=>whole) edges sourceLive firstPaid livePaid lastPaid
    exact texActualSelectedCompleteFixedParentEndpointFromAttainedStopMaterial X hk source coins s epochStart parentRow startupConstant positive room A1 Bp
      parentEntry parentOrdinal coin parentCursor latch ownsA ownsB writesA writesB parent parentInput insideParentA insideParentB observed firstOld hitOld
      cut false before firstData cutPos cutLe originEq actualEdges tariff.1 tariff.2 (Or.inl ⟨rfl,whole,done⟩) ih
  · have failure:=failedReceipt cut cutPos cutLe (before cut) failed
    have lastPaid:0<cut-1→bill (firstData (cut-1))≤(movingBill+endingBill+lateBill)*L:=by
      intro jPos
      have h:=edges (cut-1) (by omega)
      have tag:Failed (cut-1+1) (before (cut-1+1)):=by rw [prev]; exact failed
      exact h.2.2.2.2.2 jPos tag
    have tariff:=texActualCausalMovingCutoffTariffMaterial slots cut L m startupConstant firstBill movingBill endingBill lateBill true Live decorated
      before firstData cutPos cutLe mLe (fun h=>False.elim (Bool.noConfusion h)) edges sourceLive firstPaid livePaid lastPaid
    exact texActualSelectedCompleteFixedParentEndpointFromAttainedStopMaterial X hk source coins s epochStart parentRow startupConstant positive room A1 Bp
      parentEntry parentOrdinal coin parentCursor latch ownsA ownsB writesA writesB parent parentInput insideParentA insideParentB observed firstOld hitOld
      cut true before firstData cutPos cutLe originEq actualEdges tariff.1 tariff.2 (Or.inr ⟨rfl,failure.1,failure.2⟩) ih

end TwoTapes.Physical.Preparation
