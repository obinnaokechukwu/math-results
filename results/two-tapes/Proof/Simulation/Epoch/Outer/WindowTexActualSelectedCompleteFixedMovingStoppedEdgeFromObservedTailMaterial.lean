module
public import WindowTexActualSelectedMovingCausalPhysicalEdgeFromObservedTailPacketMaterial
public import WindowTexActualSelectedCompleteFixedMovingLiveRelationMaterial
public import WindowTexActualLateStationCausalInvariantMaterial
public import WindowTexActualEnlargedMeasuredMovingSlotTariffMaterial
public import WindowTexActualFirstIngressChildRecordColumnsMaterial
public import WindowTexActualVirtualRunBlockMaterial
public import WindowTexActualStrictChildSourceIntervalMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual stopped moving slot uses the same returned packet and its
measured observed ending tail. The original moving bill charges the
literal pre, two caller strokes, return and actual fit clock; the true
ending and actual late scan are accounted separately. The reached
stationary columns, source clocks, original endpoint observer and real
physical chart supply the next late invariant on the same endpoint.
No second child, future run, or failed-bit hypothesis is used. -/
theorem texActualSelectedCompleteFixedMovingStoppedEdgeFromObservedTailMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g)(hk:0<k)(K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))(coins:CoinTable)
    (s epochStart row price parentOrdinal coin parentCursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (n:Nat)(positive:0<s)(A1 Bp:Int)
    (parentLogical logical:TexActualVirtualRecordMaterial k g)(origin:Fin k → Int)(sign:Fin k → Bool)(used:Fin k → Nat)(trail:Fin k → Int)
    (ownsA ownsB writesA writesB:Int → Prop):
    let a:=TexActualEpochBaseAMaterial X.C.perm X.C.guides
    let b:=UnitRulerB X.base
    let A:=2*TexSelectedAllocatorFullA X.C.p a
    let BSize:=TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p b
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
       X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.D X.C.E X.last
    let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
       X.basePositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.E
    let Q:=0+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial pos.count close.count+1
    let S:=texActualSelectedCompleteFixedDecodedSentinelChoiceMaterial X hk K
    let P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) X.A.ha X.B.hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec X.A.hA X.C.pPositive X.B.hB X.C.pPositive X.B.hd X.B.hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base X.C.hPositive)
    let V:=texNestedChildRecordView X.C.pPositive (⟨fun d l=>(X.C.E d l).1,fun d l=>(X.C.E d l).2⟩ : TexStationaryRecordView X.C.p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    let gr:=texEpochRecordGuidePos X.C.hPositive
    let _recordLeft:=texEpochRecordLeftRead X.C.hPositive
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let returned:=lift (texActualR6ReturnedModeMaterial 0 W)
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let workHigh:=fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead X.A.ha X.A.hA X.C.pPositive (stationarySlotOld (by decide:0<2) w)))
    let permanentA:=fun w:Option (TexTwoTapeOriginalWord A BSize)=>match w with
      | some (.inl x)=>some (texActualRootSelectedDeepAReadMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive x)
      | _=>none
    let stationaryB:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive
    let zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let entry:=lift (texActualR6PreparedModeMaterial 0 W)
    let peek:=lift (texActualR6PeekModeMaterial 0 W)
    let blocks:=k+10
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let u:=texShortScale s
    let jSlot:=1+n
    let _ordinary:=decide (jSlot+1<2^u)
    let _center:=texActualMovingCenterAtMaterial origin sign used n
    let ordinal:=parentOrdinal+jSlot*m
    let cursor:=parentCursor+jSlot*m
    let A2:=A1+Int.ofNat (jSlot*(K*m))
    let D0:=Bp+Int.ofNat s
    let W0:=D0+Int.ofNat (4*L+1)
    let Bc:=W0+Int.ofNat ((blocks+2)*m)
    let B0:=W0+Int.ofNat ((blocks+1)*m-1)
    let ALo:=Bc-2-Int.ofNat (u-1)
    let _saved:=W0+Int.ofNat (7*m+1)
    let _guide:=fun w:Fin BSize=>decide (texRefinedActualFullBpRead X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr w=(1:Fin 2))
    let _nav:=texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    let mode:=lift (if _ordinary then texActualR6MovingSaverModeMaterial 0 W else texActualR6MovingIncomingModeMaterial 0 W)
    let Aobs:=fun w=>consumedPackedKeepB X.A.ha0 (texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive w)
    let Bobs:=texActualHeaderDigitObserveMaterial X.B.hd X.B.hr gr
    let State:=TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q (10*BSize^5+1) 1 k g))
      (TexTwoTapeOriginalWord A BSize) (OriginalPaperParallelAction k (Fin g))
    let headerObserve:=fun w:Option (TexTwoTapeOriginalWord A BSize)=>match w with
      | some (.inr y)=>some (token y,first y,last y)
      | _=>none
    ∀ (parent x:Configuration Q A BSize)(parentCoin:Nat)(parentLatch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
      (referenceA:Int → Fin A)(referenceB:Int → Fin BSize),
    let originState:=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) parent (0:Fin 1) parentOrdinal parentCoin parentCursor parentLatch
    let liveState:=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) x (0:Fin 1) ordinal coin cursor latch
    let fence:=fun z:State=>
      ((ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))∧
        A1≤z.work.header.heads 0∧z.work.header.heads 0<A1+Int.ofNat (K*L)∧
        Bp≤z.work.header.heads 1∧z.work.header.heads 1<Bp+Int.ofNat ((blocks+15)*L))∧
      (∀ i<s,headerObserve (z.work.tape (1,Bp+Int.ofNat i))=headerObserve (originState.work.tape (1,Bp+Int.ofNat i)))∧
      (∀ i,permanentA (z.work.tape (0,i))=permanentA (originState.work.tape (0,i)))
    TexActualRecursiveFrameInputMaterial zero entry workHigh token first last U V source epochStart row s K (blocks+15)
      A1 Bp parent parentLogical parentOrdinal parentCursor ownsA ownsB writesA writesB →
    (∀ z,ownsA z → A1≤z∧z<A1+Int.ofNat (K*L)) →
    (∀ z,ownsB z → Bp≤z∧z<Bp+Int.ofNat ((blocks+15)*L)) →
    fence liveState →
    (∃ rows,texActualVirtualRun source (jSlot*m) parentCursor parentLogical=some (logical,rows)) →
    TexActualMovingLiveHistoryFullReferenceMaterial X.A.ha0 X.C.pPositive X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank
      mode A1 Bp D0 W0 Bc B0 ALo K L m u e n parentLogical logical origin sign used trail referenceA referenceB x →
    ∀ pack:TexActualMovingCausalPrefixPacketMaterial S P source coins epochStart price row (arity s) jSlot e K (blocks+15)
      A2 W0 Bc read marked permanentA (texEpochIncomingSlotProtected X.C.pPositive) Aobs ownsA ownsB x (0:Fin 1) ordinal coin cursor latch logical,
    (∃ savePaid incomingPaid entryPaid:Nat,pack.prePaid=savePaid+incomingPaid+entryPaid ∧ savePaid≤k*(6*m+3) ∧ incomingPaid≤k*(44*m+2*k+10) ∧ entryPaid≤(blocks+24)*m) →
    pack.returnPaid≤(2*K+blocks+45)*m+4+k*(26*m+2*k+8)+(2*blocks+3)*m →
    run S pack.finish 1=⟨peek,pack.finish.tapeA,pack.finish.tapeB,A2,Bc-1⟩ →
    (∀z,z<W0 → pack.out.tapeB z=x.tapeB z) →
    (∀ i≤4*L,stationaryB (some (.inr (referenceB (D0+Int.ofNat i))))=stationaryB (originState.work.tape (1,D0+Int.ofNat i))) →
    ∀ (tailPaid fitClock endingClock lateClock:Nat)
      (tailRows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k → Fin g))),
    let out:=run S pack.out tailPaid
    let word:=fun w l=>texSharedWindowLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E (stationarySlotOld gr w) l
    let pRead:=fun w l=>(word w l).1
    let pMarked:=fun w l=>(word w l).2
    let finalPacket:TexActualLateFramePacketMaterial Q 1 A BSize k g:=
      ⟨out,0,pack.ord,pack.co,pack.cur,pack.lat,pack.logicalOut⟩
    let nextState:=texActualLateFramePacketWrapMaterial (u:=10*BSize^5+1) finalPacket
    tailPaid=fitClock+endingClock+lateClock →
    fitClock≤k*(40*m) →
    endingClock≤(5*blocks+4*K+86+k*(102+3*K+2*k))*L →
    TexActualObservedPaidSegmentMaterial S (originalPaperPreDriver P) source coins
      (fun z=>texActualNonrootPhysicalWrap (u:=10*BSize^5+1) z (0:Fin 1) pack.ord pack.co pack.cur pack.lat)
      (texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive) Bobs returned ownsA ownsB pack.out tailPaid tailRows →
    texActualPhysicalEventTrace tailRows=[] →
    (∀ i≤4*L,∀ l:Fin k,let z:=texActualFixedRecordCoordinate parentLogical L i l
      texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E (stationarySlotOld gr (out.tapeB (D0+Int.ofNat i))) l=
        (pack.logicalOut.data l z,decide (z=pack.logicalOut.head l))) →
    (∀ i≤4*L,stationaryB (some (.inr (out.tapeB (D0+Int.ofNat i))))=stationaryB (some (.inr (x.tapeB (D0+Int.ofNat i))))) →
    (∀ i≤4*L,_recordLeft (out.tapeB (D0+Int.ofNat i))=decide (i=0)) →
    ∀ physicalChart:Nat → Configuration Q A BSize → Prop,
    physicalChart (jSlot+1) out →
    ∃ d:TexActualCausalFrameSlotDatumMaterial (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k → Fin g)) (Fin k → Fin g),
      TexActualCausalParentPhysicalEdgeMaterial P source coins stationaryB D0 L fence
        (TexActualWrappedFrameAtReturned returned A1 Bp) read marked epochStart price e row (arity s) jSlot
        (liveState,logical) (nextState,pack.logicalOut) d ∧
      d.prePaid+2+d.postPaid≤(8*blocks+3*K+122+k*(221+2*blocks+4*k))*m+
        (5*blocks+4*K+86+k*(102+3*K+2*k))*L+lateClock ∧
      TexActualVirtualStationaryColumns L read marked (fun i=>out.tapeB (D0+Int.ofNat i.val)) parentLogical pack.logicalOut ∧
      TexActualLateStationCausalInvariantMaterial (uUnit:=10*BSize^5+1) source parentCursor parentOrdinal L m (jSlot+1)
        D0 pRead pMarked stationaryB _recordLeft originState parentLogical fence physicalChart finalPacket :=by
  intro a b A BSize W pos close Q S P raw base U V read marked gr recordLeft lift returned token first last workHigh permanentA stationaryB zero entry peek
    blocks L e m u jSlot ordinary center ordinal cursor A2 D0 W0 Bc B0 ALo saved guide nav mode Aobs Bobs State headerObserve
    parent x parentCoin parentLatch referenceA referenceB originState liveState fence parentInput insideA insideB currentFence priorRun prior
    pack preBill returnBill callerOne retB refStation tailPaid fitClock endingClock lateClock tailRows out word pRead pMarked finalPacket nextState
    tailDate fitBill endBill observed quiet rawStation stationAtX leftAtOut physicalChart chart
  have date:=texActualStrictChildScaleAndDateMaterial s row jSlot epochStart positive
  have exponent:e=s-decrement s:=(texActualPhysicalShortScaleMatchesScheduleMaterial s).2.1
  have sourceAt:cursor=epochStart+(row*arity s+jSlot)*2^e:=by
    change parentCursor+jSlot*2^e=_
    rw [parentInput.2.2.2.2.1,exponent,date.2.2.2]
  have fixVirt:pack.virt=(0:Fin 1):=Subsingleton.elim _ _
  have below(i:Nat)(hi:i≤4*L):D0+Int.ofNat i<W0:=by
    have h:Int.ofNat i<Int.ofNat (4*L+1):=Int.ofNat_lt.mpr (by omega)
    exact Int.add_lt_add_left h _
  have station(i:Nat)(hi:i≤4*L):
      stationaryB (some (.inr ((run S pack.out tailPaid).tapeB (D0+Int.ofNat i))))=
        stationaryB (some (.inr (pack.out.tapeB (D0+Int.ofNat i)))):=by
    have eq:=retB (D0+Int.ofNat i) (below i hi)
    rw [eq]
    exact stationAtX i hi
  have edgeResult:=texActualSelectedMovingCausalPhysicalEdgeFromObservedTailPacketMaterial
    X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.B.hinner X.C.E hk
    S P source coins epochStart price row (arity s) jSlot K s A1 Bp ownsA ownsB x 0 ordinal coin cursor latch logical returned peek originState
    pack tailPaid tailRows callerOne insideA insideB currentFence.2.1 currentFence.2.2
    sourceAt (by rw [fixVirt]; exact observed) quiet station
  obtain ⟨d,edge,dPre,dChild,dPost,_tree,_reports⟩:=edgeResult
  rw [fixVirt] at edge
  have paidBound:d.prePaid+2+d.postPaid≤(8*blocks+3*K+122+k*(221+2*blocks+4*k))*m+
      (5*blocks+4*K+86+k*(102+3*K+2*k))*L+lateClock:=by
    obtain ⟨savePaid,incomingPaid,entryPaid,preDate,saveCap,incomingCap,entryCap⟩:=preBill
    have priced:=texActualEnlargedMeasuredMovingSlotTariffMaterial k K blocks m savePaid incomingPaid entryPaid
      pack.returnPaid fitClock 0 0 (Nat.two_pow_pos e) saveCap incomingCap entryCap
      returnBill fitBill (Nat.zero_le _) (Nat.zero_le _)
    rw [dPre,dPost,preDate,tailDate]
    omega
  have nextFence:fence nextState:=edge.2.2.2.1 _ le_rfl _ _ edge.1
  obtain ⟨priorRows,priorActual⟩:=priorRun
  have accumulated:=texActualVirtualRunJoin source (jSlot*m) m parentCursor parentLogical logical pack.logicalOut
    priorRows pack.semanticRows priorActual pack.actual
  have stepEq:(jSlot+1)*m=jSlot*m+m:=
    (Nat.add_mul jSlot 1 m).trans (congrArg (fun t:Nat=>jSlot*m+t) (Nat.one_mul m))
  have ordEq:pack.ord=parentOrdinal+(jSlot+1)*m:=by
    rw [pack.ordEq]
    change parentOrdinal+jSlot*m+m=parentOrdinal+(jSlot+1)*m
    calc
      _=parentOrdinal+(jSlot*m+m):=Nat.add_assoc _ _ _
      _=_:=congrArg (fun t:Nat=>parentOrdinal+t) stepEq.symm
  have curEq:pack.cur=parentCursor+(jSlot+1)*m:=by
    rw [pack.curEq]
    change parentCursor+jSlot*m+m=parentCursor+(jSlot+1)*m
    calc
      _=parentCursor+(jSlot*m+m):=Nat.add_assoc _ _ _
      _=_:=congrArg (fun t:Nat=>parentCursor+t) stepEq.symm
  have rawCols:TexActualVirtualStationaryColumns L pRead pMarked (fun i=>out.tapeB (D0+Int.ofNat i.val)) parentLogical pack.logicalOut:=by
    intro i l
    have hi:i.val≤4*L:=by omega
    have held:=rawStation i.val hi l
    exact ⟨congrArg Prod.fst held,congrArg Prod.snd held⟩
  have selectedCols:TexActualVirtualStationaryColumns L read marked (fun i=>out.tapeB (D0+Int.ofNat i.val)) parentLogical pack.logicalOut:=by
    intro i l
    let w:=out.tapeB (D0+Int.ofNat i.val)
    have hi:i.val≤4*L:=by omega
    have h:=rawStation i.val hi l
    have rawEq:=texActualSelectedColumnMatchesSharedWindowMaterial X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.E w l
    have selected:=texActualSelectedFullReaderColumnMaterial X.A.hA X.C.pPositive X.B.hB X.C.pPositive X.B.hd X.B.hr X.C.hPositive raw X.C.E w l
    exact ⟨selected.1.trans ((congrArg Prod.fst rawEq.symm).trans (congrArg Prod.fst h)),
      selected.2.1.trans ((congrArg Prod.snd rawEq.symm).trans (congrArg Prod.snd h))⟩
  have stationOrigin(i:Nat)(hi:i≤4*L):stationaryB (nextState.work.tape (1,D0+Int.ofNat i))=stationaryB (originState.work.tape (1,D0+Int.ofNat i)):=by
    change stationaryB (some (.inr (out.tapeB (D0+Int.ofNat i))))=_
    rw [stationAtX i hi,prior.beforeW _ (below i hi)]
    exact refStation i hi
  have nextInvariant:TexActualLateStationCausalInvariantMaterial (uUnit:=10*BSize^5+1) source parentCursor parentOrdinal L m (jSlot+1)
      D0 pRead pMarked stationaryB recordLeft originState parentLogical fence physicalChart finalPacket:=by
    refine ⟨curEq,ordEq,?_,rawCols,nextFence,stationOrigin,leftAtOut,chart⟩
    use priorRows++pack.semanticRows
    have eq:(jSlot+1)*m=jSlot*m+m:=by rw [Nat.add_mul,Nat.one_mul]
    rw [eq]
    exact accumulated
  exact ⟨d,edge,paidBound,selectedCols,nextInvariant⟩

end TwoTapes.Physical.Preparation
