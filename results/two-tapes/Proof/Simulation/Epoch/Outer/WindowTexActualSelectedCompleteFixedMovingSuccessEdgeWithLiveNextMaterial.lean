module
public import WindowTexActualSelectedMovingCausalPhysicalEdgeFromSamePacketParentHeaderMaterial
public import WindowTexActualSelectedCompleteFixedMovingLiveRelationMaterial
public import WindowTexActualMovingObservedQuietPrefixMaterial
public import WindowTexActualEnlargedMeasuredMovingSlotAndNextDecisionTariffMaterial
public import WindowTexActualVirtualRunBlockMaterial
public import WindowTexActualStrictChildSourceIntervalMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual successful selected moving slot on the same one strict
child packet and measured successful quiet tail. The exact edge,
next physical Live and original source dates are derived jointly;
no second execution or independently assumed next state. -/
theorem texActualSelectedCompleteFixedMovingSuccessEdgeWithLiveNextMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g)(hk:0<k)(K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))(coins:CoinTable)
    (s epochStart row price parentOrdinal coin parentCursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (n:Nat)(positive:0<s)(_Kroom:8≤K)(more:1+n+1<2^texShortScale s)(A1 Bp:Int)
    (parentLogical logical:TexActualVirtualRecordMaterial k g)(origin:Fin k→Int)(sign:Fin k→Bool)(used:Fin k→Nat)(trail:Fin k→Int)
    (ownsA ownsB writesA writesB:Int→Prop):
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
    let _recordLeft:=fun w:Fin BSize=>texEpochRecordLeftRead X.C.hPositive w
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
    let mode:=lift (texActualR6MovingSaverModeMaterial 0 W)
    let target:=lift (if jSlot+2=2^u then texActualR6MovingIncomingModeMaterial 0 W else texActualR6MovingSaverModeMaterial 0 W)
    let Aobs:=fun w=>consumedPackedKeepB X.A.ha0 (texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive w)
    let Bobs:=texActualHeaderDigitObserveMaterial X.B.hd X.B.hr gr
    let State:=TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q (10*BSize^5+1) 1 k g))
      (TexTwoTapeOriginalWord A BSize) (OriginalPaperParallelAction k (Fin g))
    let headerObserve:=fun w:Option (TexTwoTapeOriginalWord A BSize)=>match w with
      | some (.inr y)=>some (token y,first y,last y)
      | _=>none
    ∀ (parent x:Configuration Q A BSize)(parentCoin:Nat)(parentLatch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
      (referenceA:Int→Fin A)(referenceB:Int→Fin BSize),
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
    (∀ z,ownsA z→A1≤z∧z<A1+Int.ofNat (K*L)) →
    (∀ z,ownsB z→Bp≤z∧z<Bp+Int.ofNat ((blocks+15)*L)) →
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
    (∀z,z<W0→pack.out.tapeB z=x.tapeB z) →
    ∀ (out:Configuration Q A BSize)(tailPaid fitClock shiftClock successClock decisionClock:Nat),
    out=run S pack.out tailPaid →
    tailPaid=fitClock+shiftClock+successClock+decisionClock →
    fitClock≤k*(40*m) → shiftClock≤k*((2*blocks+82)*m) → successClock≤(2*blocks+K+28)*m → decisionClock≤(2*blocks+3)*m →
    (∀t≤tailPaid,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t
      (texActualNonrootPhysicalWrap (u:=10*BSize^5+1) pack.out (0:Fin 1) pack.ord pack.co pack.cur pack.lat)=
      some (texActualNonrootPhysicalWrap (u:=10*BSize^5+1) (run S pack.out t) (0:Fin 1) pack.ord pack.co pack.cur pack.lat,
        texTwoTapeOriginalQuietReports (run S pack.out) pack.cur pack.ord 0 t)) →
    TexActualMovingLiveHistoryFullReferenceMaterial X.A.ha0 X.C.pPositive X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank
      target A1 Bp D0 W0 Bc B0 ALo K L m u e (n+1) parentLogical pack.logicalOut origin sign used trail referenceA referenceB out →
    TexActualMovingObservedQuietPrefixMaterial S ownsA ownsB Aobs Bobs returned Bp s pack.out tailPaid →
    let nextState:=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) out (0:Fin 1) pack.ord pack.co pack.cur pack.lat
    ∃ d:TexActualCausalFrameSlotDatumMaterial (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) (Fin k→Fin g),
      TexActualCausalParentPhysicalEdgeMaterial P source coins stationaryB D0 L fence
        (TexActualWrappedFrameAtReturned returned A1 Bp) read marked epochStart price e row (arity s) jSlot
        (liveState,logical) (nextState,pack.logicalOut) d ∧
      d.prePaid+2+d.postPaid≤(8*blocks+3*K+122+k*(221+2*blocks+4*k))*m ∧
      TexActualSelectedCompleteFixedMovingLiveRelationMaterial X hk K s source A1 Bp parentLogical parentOrdinal parentCursor
        origin sign used trail referenceA referenceB fence (jSlot+1) (nextState,pack.logicalOut) :=by
  intro a b A BSize W pos close Q S P raw base U V read marked gr recordLeft lift returned token first last workHigh permanentA stationaryB zero entry peek
    blocks L e m u jSlot ordinary center ordinal cursor A2 D0 W0 Bc B0 ALo saved guide nav mode target Aobs Bobs State headerObserve
    parent x parentCoin parentLatch referenceA referenceB originState liveState fence parentInput insideA insideB currentFence priorRun prior
    pack preBill returnBill callerOne retB out tailPaid fitClock shiftClock successClock decisionClock outEq tailDate fitBill shiftBill successBill decisionBill tailWork nextHistory obs nextState
  have date:=texActualStrictChildScaleAndDateMaterial s row jSlot epochStart positive
  have exponent:e=s-decrement s:=(texActualPhysicalShortScaleMatchesScheduleMaterial s).2.1
  have sourceAt:cursor=epochStart+(row*arity s+jSlot)*2^e:=by
    change parentCursor+jSlot*2^e=_
    rw [parentInput.2.2.2.2.1,exponent,date.2.2.2]
  have fixVirt:pack.virt=(0:Fin 1):=Subsingleton.elim _ _
  have station(i:Nat)(hi:i≤4*L):
      stationaryB (some (.inr ((run S pack.out tailPaid).tapeB (D0+Int.ofNat i))))=
        stationaryB (some (.inr (pack.out.tapeB (D0+Int.ofNat i)))):=by
    have below:D0+Int.ofNat i<W0:=by
      have h:Int.ofNat i<Int.ofNat (4*L+1):=Int.ofNat_lt.mpr (by omega)
      exact Int.add_lt_add_left h _
    rw [←outEq]
    have held:out.tapeB (D0+Int.ofNat i)=pack.out.tapeB (D0+Int.ofNat i):=
      (nextHistory.beforeW _ below).trans ((prior.beforeW _ below).symm.trans (retB _ below).symm)
    rw [held]
  have edgeResult:=texActualSelectedMovingCausalPhysicalEdgeFromSamePacketParentHeaderMaterial
    X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.B.hinner X.C.E hk
    S P source coins epochStart price row (arity s) jSlot K s A1 Bp ownsA ownsB x 0 ordinal coin cursor latch logical returned peek originState
    pack tailPaid callerOne insideA insideB currentFence.2.1 currentFence.2.2
    sourceAt (by rw [fixVirt]; exact tailWork)
    (fun t ht=>⟨obs.visits t ht,obs.aFields t ht,obs.bFields t ht⟩)
    (fun t ht=>obs.proper t ht.le) station
  obtain ⟨d,edge,dPre,dChild,dPost,_tree,_reports⟩:=edgeResult
  rw [fixVirt,←outEq] at edge
  have paidBound:d.prePaid+2+d.postPaid≤(8*blocks+3*K+122+k*(221+2*blocks+4*k))*m:=by
    obtain ⟨savePaid,incomingPaid,entryPaid,preDate,saveCap,incomingCap,entryCap⟩:=preBill
    have priced:=texActualEnlargedMeasuredMovingSlotAndNextDecisionTariffMaterial k K blocks m savePaid incomingPaid entryPaid
      pack.returnPaid fitClock shiftClock successClock decisionClock (Nat.two_pow_pos e) saveCap incomingCap entryCap
      returnBill fitBill shiftBill successBill decisionBill
    rw [dPre,dPost,preDate,tailDate]
    omega
  have nextFence:fence nextState:=edge.2.2.2.1 _ le_rfl _ _ edge.1
  obtain ⟨priorRows,priorActual⟩:=priorRun
  have accumulated:=texActualVirtualRunJoin source (jSlot*m) m parentCursor parentLogical logical pack.logicalOut
    priorRows pack.semanticRows priorActual pack.actual
  have stepEq:(jSlot+1)*m=jSlot*m+m:=(Nat.add_mul jSlot 1 m).trans (congrArg (fun t:Nat=>jSlot*m+t) (Nat.one_mul m))
  have ordEq:pack.ord=parentOrdinal+(jSlot+1)*m:=by
    calc
      pack.ord=parentOrdinal+jSlot*m+m:=pack.ordEq
      _=parentOrdinal+(jSlot*m+m):=Nat.add_assoc _ _ _
      _=parentOrdinal+(jSlot+1)*m:=congrArg (fun t:Nat=>parentOrdinal+t) stepEq.symm
  have curEq:pack.cur=parentCursor+(jSlot+1)*m:=by
    calc
      pack.cur=parentCursor+jSlot*m+m:=pack.curEq
      _=parentCursor+(jSlot*m+m):=Nat.add_assoc _ _ _
      _=parentCursor+(jSlot+1)*m:=congrArg (fun t:Nat=>parentCursor+t) stepEq.symm
  have nextLive:TexActualSelectedCompleteFixedMovingLiveRelationMaterial X hk K s source A1 Bp parentLogical parentOrdinal parentCursor
      origin sign used trail referenceA referenceB fence (jSlot+1) (nextState,pack.logicalOut):=by
    refine ⟨by omega,more,nextFence,?_,out,pack.co,pack.lat,?_,?_⟩
    · use priorRows++pack.semanticRows
      rw [stepEq]
      exact accumulated
    · dsimp only [nextState]; rw [ordEq,curEq]
    · have nEq:jSlot+1-1=n+1:=by dsimp only [jSlot]; omega
      rw [nEq]
      exact nextHistory
  exact ⟨d,edge,paidBound,nextLive⟩

end TwoTapes.Physical.Preparation
