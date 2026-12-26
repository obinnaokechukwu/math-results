module
public import WindowTexActualSelectedCompleteFixedMovingStoppedEdgeFromObservedTailMaterial
public import WindowTexActualSelectedCompleteFixedMovingLastTailObservedPacketMaterial
public import WindowTexActualVirtualEventChronologyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Real last moving child and measured last ending, with the same actual
packet. The native stopped edge joins its paid tail and returns the true
parent homes, selected stationary columns and independent RecordLeft. -/
theorem texActualSelectedCompleteFixedMovingLastEdgeFromActualReturnMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g)(hk:0<k)(K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))(coins:CoinTable)
    (s epochStart row price parentOrdinal coin parentCursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (n:Nat)(positive:0<s)(Kroom:8≤K)(lastSlot:1+n+1=2^texShortScale s)(A1 Bp:Int)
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
    let _saved:=W0+Int.ofNat (7*m+1)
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
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((blocks+15)*L) → ownsB z∧writesB z) →
    TexActualMovingReturnedPhysicalStageMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive
      X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank
      (lift (texActualR6MovingLastEntryMaterial 0 W rfl))
      false A2 W0 Bc B0 ALo m u e jSlot K pack.returnPaid center sign used pack.logicalOut x pack.resumed pack.out →
    (∀z,z<A2∨A2+Int.ofNat (K*m)≤z → pack.out.tapeA z=x.tapeA z) →
    (∀z,Bp≤z → z≤Bc-2 → guide (pack.out.tapeB z)=decide (z=Bp)) →
    (∀z,W0≤z → z≤Bc-2 → recordLeft (pack.out.tapeB z)=decide (z=W0)) →
    ∃ (finalPacket:TexActualLateFramePacketMaterial Q 1 A BSize k g)
      (d:TexActualCausalFrameSlotDatumMaterial (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k → Fin g)) (Fin k → Fin g)),
      TexActualCausalParentPhysicalEdgeMaterial P source coins stationaryB D0 L fence
        (TexActualWrappedFrameAtReturned returned A1 Bp) read marked epochStart price e row (arity s) jSlot
        (liveState,logical) (texActualLateFramePacketWrapMaterial (u:=10*BSize^5+1) finalPacket,finalPacket.logical) d ∧
      d.prePaid+2+d.postPaid≤(8*blocks+3*K+122+k*(221+2*blocks+4*k))*m+
        (5*blocks+4*K+86+k*(102+3*K+2*k))*L ∧
      (finalPacket.cfg.state=returned∧finalPacket.cfg.headA=A1∧finalPacket.cfg.headB=Bp) ∧
      TexActualVirtualStationaryColumns L read marked (fun i=>finalPacket.cfg.tapeB (D0+Int.ofNat i.val)) parentLogical finalPacket.logical ∧
      (∀ i≤4*L,recordLeft (finalPacket.cfg.tapeB (D0+Int.ofNat i))=decide (i=0)) :=by
  intro a b A BSize W pos close Q S P raw base U V read marked gr recordLeft lift returned token first last workHigh permanentA stationaryB zero entry peek
    blocks L e m u jSlot ordinary center ordinal cursor A2 D0 W0 Bc B0 ALo saved guide nav mode Aobs Bobs State headerObserve
    parent x parentCoin parentLatch allocated referenceB referenceA originState liveState fence parentInput insideA insideB currentFence priorRun prior
    pack preBill returnBill callerOne retB refStation usedCap radius aRect bRect stage retOff retRawHome retLastLeft
  have tail:=texActualSelectedCompleteFixedMovingLastTailObservedPacketMaterial X hk K source coins (0:Fin 1)
    pack.ord pack.co pack.cur pack.lat ownsA ownsB writesA writesB s n positive Kroom lastSlot A1 Bp mode
    x pack.resumed pack.out pack.returnPaid parentLogical logical pack.logicalOut origin sign used trail referenceA referenceB prior
    cursor pack.semanticRows pack.actual usedCap radius aRect bRect stage retOff retB retRawHome retLastLeft
  obtain ⟨lastMode,lastA,lastB,observed,rawStation,stationAtX,leftAtOut,endBill⟩:=tail
  let flag:=run S pack.out 1
  let base:=phaseSpliceView (0:Fin 2) flag
  let counts:=fun (l:Fin k) (_:Nat)=>used l
  let d:=((Bc-1)-base.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)
  let rPaid:=d+u+u+(jSlot*(2*u+1+K*m)+2*u)
  let reset:=texActualConcreteMovingPostResetReachedMaterial hk X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E base rPaid
  let wPaid:=(reset.headB-W0).toNat+1+1+1+1+(6*m+1)
  let cost:=fun l:Fin k=>texOriginalActualMovingWritebackLanePaid l.val m K L n A1 D0 W0 (trail l) (sign l) (counts l)
  let bPaid:=texActualLaneClockMaterial cost k
  let written:=texActualConcreteMovingPostWritebackReachedMaterial hk X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E base rPaid A1 D0 W0 trail L K m n sign counts
  let dPaid:=1+(((Bc-1)-written.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+u)+(((Bc-2)-written.headB).toNat+1+1)
  let decided:=texActualConcreteMovingPostDecisionReachedMaterial hk X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E base rPaid A1 D0 W0 Bc ALo trail L K m n u sign counts
  let fPaid:=((Bc-1)-decided.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)
  let hPaid:=s+4*L+1+6*m+1
  let isLast:=jSlot+1=2^u
  let paid:=rPaid+wPaid+bPaid+dPaid+(if isLast then hPaid else fPaid)
  let total:=1+paid
  let finish:=run S pack.out total
  let tailRows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k → Fin g)):=
    texTwoTapeOriginalQuietReports (run S pack.out) pack.cur pack.ord 0 1++
    texTwoTapeOriginalQuietReports (run S flag) pack.cur pack.ord 0 paid
  have quiet:texActualPhysicalEventTrace tailRows=[]:=by
    dsimp only [tailRows]
    simp only [texActualPhysicalEventTraceAppend,texActualQuietWorkNoVirtualEvents,List.nil_append]
  let physicalChart:=fun (_:Nat) (cfg:Configuration Q A BSize)=>cfg.state=returned∧cfg.headA=A1∧cfg.headB=Bp
  have chart:physicalChart (jSlot+1) finish:=⟨lastMode,lastA,lastB⟩
  have core:=texActualSelectedCompleteFixedMovingStoppedEdgeFromObservedTailMaterial X hk K source coins s epochStart row price parentOrdinal coin parentCursor latch
    n positive A1 Bp parentLogical logical origin sign used trail ownsA ownsB writesA writesB parent x parentCoin parentLatch referenceA referenceB parentInput
    insideA insideB currentFence priorRun prior pack preBill returnBill callerOne retB refStation
    total 0 total 0 tailRows (by simp only [Nat.zero_add,Nat.add_zero]) (Nat.zero_le _) endBill observed quiet rawStation stationAtX leftAtOut physicalChart chart
  obtain ⟨d,edge,paidBound,columns,_invariant⟩:=core
  refine ⟨⟨finish,0,pack.ord,pack.co,pack.cur,pack.lat,pack.logicalOut⟩,d,edge,?_,⟨lastMode,lastA,lastB⟩,columns,leftAtOut⟩
  simpa only [Nat.add_zero] using paidBound

end TwoTapes.Physical.Preparation
