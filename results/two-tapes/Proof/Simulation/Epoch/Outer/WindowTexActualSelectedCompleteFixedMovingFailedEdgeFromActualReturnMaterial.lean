module
public import WindowTexActualSelectedCompleteFixedMovingStoppedEdgeFromObservedTailMaterial
public import WindowTexActualSelectedCompleteFixedMovingFailedTailObservedPacketMaterial
public import WindowTexActualSelectedMovingFailedCompleteScanPaidCapMaterial
public import WindowTexActualVirtualEventChronologyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

theorem texActualSelectedCompleteFixedMovingFailedEdgeFromActualReturnMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g)(hk:0<k)(K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))(coins:CoinTable)
    (s epochStart row price parentOrdinal coin parentCursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (n:Nat)(positive:0<s)(Kroom:8≤K)(more:1+n+1<2^texShortScale s)(A1 Bp:Int)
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
    let recordLeft:=fun w:Fin BSize=>texEpochRecordLeftRead X.C.hPositive w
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
    let ordinary:=decide (jSlot+1<2^u)
    let center:=texActualMovingCenterAtMaterial origin sign used n
    let ordinal:=parentOrdinal+jSlot*m
    let cursor:=parentCursor+jSlot*m
    let A2:=A1+Int.ofNat (jSlot*(K*m))
    let D0:=Bp+Int.ofNat s
    let W0:=D0+Int.ofNat (4*L+1)
    let Bc:=W0+Int.ofNat ((blocks+2)*m)
    let B0:=W0+Int.ofNat ((blocks+1)*m-1)
    let ALo:=Bc-2-Int.ofNat (u-1)
    let saved:=W0+Int.ofNat (7*m+1)
    let guide:=fun w:Fin BSize=>decide (texRefinedActualFullBpRead X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr w=(1:Fin 2))
    let _nav:=texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    let mode:=lift (if ordinary then texActualR6MovingSaverModeMaterial 0 W else texActualR6MovingIncomingModeMaterial 0 W)
    let Aobs:=fun w=>consumedPackedKeepB X.A.ha0 (texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive w)
    let _Bobs:=texActualHeaderDigitObserveMaterial X.B.hd X.B.hr gr
    let State:=TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q (10*BSize^5+1) 1 k g))
      (TexTwoTapeOriginalWord A BSize) (OriginalPaperParallelAction k (Fin g))
    let headerObserve:=fun w:Option (TexTwoTapeOriginalWord A BSize)=>match w with
      | some (.inr y)=>some (token y,first y,last y)
      | _=>none
    ∀ (parent x:Configuration Q A BSize)(parentCoin:Nat)(parentLatch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
      (allocated:Configuration Q A BSize)(referenceB:Int → Fin BSize),
    let referenceA:=allocated.tapeA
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
    (∀l,used l≤m) →
    (∀l,parentLogical.head l-Int.ofNat m≤origin l∧origin l≤parentLogical.head l+Int.ofNat m) →
    (∀l,center l-Int.ofNat m≤logical.head l∧logical.head l≤center l+Int.ofNat m) →
    (∃l:Fin k,¬(texActualSignedShiftedCenterMaterial center sign used l-Int.ofNat m≤pack.logicalOut.head l∧
      pack.logicalOut.head l≤texActualSignedShiftedCenterMaterial center sign used l+Int.ofNat m)) →
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((blocks+15)*L) → ownsB z∧writesB z) →
    TexActualMovingReturnedPhysicalStageMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive
      X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank
      (lift (texActualR6MovingFitModeMaterial 0 W rfl ⟨0,Nat.mul_pos (by decide:0<90) (Nat.succ_pos (k-1))⟩))
      true A2 W0 Bc B0 ALo m u e jSlot K pack.returnPaid center sign used pack.logicalOut x pack.resumed pack.out →
    (∀z,z<A2∨A2+Int.ofNat (K*m)≤z → pack.out.tapeA z=x.tapeA z) →
    (∀z,Bp≤z → z≤Bc-2 → guide (pack.out.tapeB z)=decide (z=Bp)) →
    (∀z,W0≤z → z≤Bc-2 → z≠saved → recordLeft (pack.out.tapeB z)=decide (z=W0)) →
    (∀i<s,(texChildHeaderPackedWriter X.B.hd).last (unitRulerOld X.B.hr (stationarySlotOld gr (referenceB (Bp+Int.ofNat i))))=decide (i+1=s)) →
    (∀i<e,let w:=texFixedSecondFirstShortShelf X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld gr (referenceB (Bp+Int.ofNat i)));
      unaryShortShelfActive X.B.hb w=true∧unaryShortShelfFirst w=decide (i=0)∧unaryShortShelfLast w=decide (i+1=e)) →
    let word:=fun w l=>texSharedWindowLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E (stationarySlotOld gr w) l
    let pRead:=fun w l=>(word w l).1
    let pMarked:=fun w l=>(word w l).2
    let maxA:=A1+Int.ofNat ((2^u)*(K*m)-1)
    let liveMode:=lift (texActualR6CoreModeMaterial 0 W 4 ⟨0,by change 0<10; decide⟩)
    let physicalChart:=TexActualLatePhysicalChartMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.C.hPositive
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hr liveMode returned allocated A1 maxA Bp Bc B0 ALo s e K m u
    ∃ (finalPacket:TexActualLateFramePacketMaterial Q 1 A BSize k g)
      (d:TexActualCausalFrameSlotDatumMaterial (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) (Fin k→Fin g)),
      TexActualCausalParentPhysicalEdgeMaterial P source coins stationaryB D0 L fence
        (TexActualWrappedFrameAtReturned returned A1 Bp) read marked epochStart price e row (arity s) jSlot
        (liveState,logical) (texActualLateFramePacketWrapMaterial (u:=10*BSize^5+1) finalPacket,finalPacket.logical) d ∧
      d.prePaid+2+d.postPaid≤((8*blocks+3*K+122+k*(221+2*blocks+4*k))+
        (5*blocks+4*K+86+k*(102+3*K+2*k))+(5*K+150+6*(blocks+2)+56*k))*L ∧
      TexActualLateStationCausalInvariantMaterial (uUnit:=10*BSize^5+1) source parentCursor parentOrdinal L m (jSlot+1)
        D0 pRead pMarked stationaryB recordLeft originState parentLogical fence physicalChart finalPacket :=by
  intro a b A BSize W pos close Q S P raw base U V read marked gr recordLeft lift returned token first last workHigh permanentA stationaryB zero entry peek
    blocks L e m u jSlot ordinary center ordinal cursor A2 D0 W0 Bc B0 ALo saved guide nav mode Aobs Bobs State headerObserve
    parent x parentCoin parentLatch allocated referenceB referenceA originState liveState fence parentInput insideA insideB currentFence priorRun prior
    pack preBill returnBill callerOne retB refStation usedCap radius oldFit failure aRect bRect stage retOff retRawHome retLeft header shelf
    word pRead pMarked maxA liveMode physicalChart
  have tail:=texActualSelectedCompleteFixedMovingFailedTailObservedPacketMaterial X hk K source coins pack.ord pack.co pack.cur pack.lat
    ownsA ownsB writesA writesB s n positive Kroom more A1 Bp mode x pack.resumed pack.out pack.returnPaid parentLogical logical pack.logicalOut
    origin sign used trail allocated referenceB prior cursor pack.semanticRows pack.actual usedCap radius oldFit failure aRect bRect stage retOff retB retRawHome retLeft header shelf
  obtain ⟨_mode,_poseA,_poseB,observed,rawStation,stationAtX,leftAtOut,fitBill,endBill,_scanBill,chart⟩:=tail
  let fitPaid:=texActualLaneClockMaterial (fun l:Fin k=>texOriginalActualFitLanePaid m (used l)) k
  let tested:=run S pack.out fitPaid
  let flag:=run S tested (m+4)
  let base:=phaseSpliceView (0:Fin 2) flag
  let counts:=fun (l:Fin k) (_:Nat)=>used l
  let d:=((Bc-1)-base.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)
  let rPaid:=d+u+u+(jSlot*(2*u+1+K*m)+2*u)
  let reset:=texActualConcreteMovingPostResetReachedMaterial hk X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E base rPaid
  let wPaid:=(reset.headB-W0).toNat+1+1+1+1+(6*m+1)
  let _wall:=texActualConcreteMovingPostWallReachedMaterial hk X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E base rPaid W0 m
  let cost:=fun l:Fin k=>texOriginalActualMovingWritebackLanePaid l.val m K L n A1 D0 W0 (trail l) (sign l) (counts l)
  let bPaid:=texActualLaneClockMaterial cost k
  let written:=texActualConcreteMovingPostWritebackReachedMaterial hk X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E base rPaid A1 D0 W0 trail L K m n sign counts
  let dPaid:=1+(((Bc-1)-written.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+u)+(((Bc-2)-written.headB).toNat+1+1)
  let decided:=texActualConcreteMovingPostDecisionReachedMaterial hk X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E base rPaid A1 D0 W0 Bc ALo trail L K m n u sign counts
  let fPaid:=((Bc-1)-decided.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)
  let hPaid:=s+4*L+1+6*m+1
  let last:=jSlot+1=2^u
  let _flagPaid:=if last then 1 else m+4
  let paid:=rPaid+wPaid+bPaid+dPaid+(if last then hPaid else fPaid)
  let postOut:=run S flag paid
  let scanPaid:=(u+u)+(jSlot*(1+(4*u+3+K*m))+1)
  let middle:=run S postOut scanPaid
  let scanTail:=((Bc-1)-ALo).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u+(1+K*m)
  let total:=fitPaid+(m+4)+paid+(scanPaid+scanTail)
  let finish:=run S pack.out total
  let tailRows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)):=
    (((texTwoTapeOriginalQuietReports (run S pack.out) pack.cur pack.ord 0 fitPaid++
       texTwoTapeOriginalQuietReports (run S tested) pack.cur pack.ord 0 (m+4))++
       texTwoTapeOriginalQuietReports (run S flag) pack.cur pack.ord 0 paid)++
       (texTwoTapeOriginalQuietReports (run S postOut) pack.cur pack.ord 0 scanPaid++
        texTwoTapeOriginalQuietReports (run S middle) pack.cur pack.ord 0 scanTail))
  have quiet:texActualPhysicalEventTrace tailRows=[]:=by
    dsimp only [tailRows]
    simp only [texActualPhysicalEventTraceAppend,texActualQuietWorkNoVirtualEvents,List.nil_append]
  have scanBill:=texActualSelectedMovingFailedCompleteScanPaidCapMaterial s k K n positive Kroom more A1 Bp ownsA ownsB writesA writesB aRect bRect
  have core:=texActualSelectedCompleteFixedMovingStoppedEdgeFromObservedTailMaterial X hk K source coins s epochStart row price parentOrdinal coin parentCursor latch
    n positive A1 Bp parentLogical logical origin sign used trail ownsA ownsB writesA writesB parent x parentCoin parentLatch referenceA referenceB parentInput
    insideA insideB currentFence priorRun prior pack preBill returnBill callerOne retB refStation
    total fitPaid ((m+4)+paid) (scanPaid+scanTail) tailRows
    (by change fitPaid+(m+4)+paid+(scanPaid+scanTail)=_; omega) fitBill endBill observed quiet rawStation stationAtX leftAtOut physicalChart chart
  obtain ⟨d,edge,paidBound,_columns,invariant⟩:=core
  have mLe:m≤L:=by
    change 2^texShortExponent s≤2^s
    exact Nat.pow_le_pow_right (by decide:0<2) (by rw [(texActualPhysicalShortScaleMatchesScheduleMaterial s).2.1]; omega)
  have broad:(8*blocks+3*K+122+k*(221+2*blocks+4*k))*m≤(8*blocks+3*K+122+k*(221+2*blocks+4*k))*L:=Nat.mul_le_mul_left _ mLe
  have scanned:scanPaid+scanTail≤(5*K+150+6*(blocks+2)+56*k)*L:=scanBill
  refine ⟨⟨finish,0,pack.ord,pack.co,pack.cur,pack.lat,pack.logicalOut⟩,d,edge,?_,invariant⟩
  calc
    d.prePaid+2+d.postPaid≤(8*blocks+3*K+122+k*(221+2*blocks+4*k))*m+
      (5*blocks+4*K+86+k*(102+3*K+2*k))*L+(scanPaid+scanTail):=paidBound
    _≤(8*blocks+3*K+122+k*(221+2*blocks+4*k))*L+
        (5*blocks+4*K+86+k*(102+3*K+2*k))*L+(5*K+150+6*(blocks+2)+56*k)*L:=
      Nat.add_le_add (Nat.add_le_add_right broad _) scanned
    _=_:=by
      let a:=8*blocks+3*K+122+k*(221+2*blocks+4*k)
      let b:=5*blocks+4*K+86+k*(102+3*K+2*k)
      let c:=5*K+150+6*(blocks+2)+56*k
      change a*L+b*L+c*L=(a+b+c)*L
      calc
        a*L+b*L+c*L=(a+b)*L+c*L:=congrArg (fun t:Nat=>t+c*L) (Nat.add_mul a b L).symm
        _=(a+b+c)*L:=(Nat.add_mul (a+b) c L).symm

end TwoTapes.Physical.Preparation
