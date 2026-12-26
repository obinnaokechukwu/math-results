module
public import WindowTexActualSelectedCompleteFixedMovingSuccessEdgeWithLiveNextMaterial
public import WindowTexActualSelectedCompleteFixedMovingSuccessfulAdvanceMaterial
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
theorem texActualSelectedCompleteFixedMovingPassingEdgeFromActualReturnMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g)(hk:0<k)(K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))(coins:CoinTable)
    (s epochStart row price parentOrdinal coin parentCursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (n:Nat)(positive:0<s)(Kroom:8≤K)(more:1+n+1<2^texShortScale s)(A1 Bp:Int)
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
    let nav:=texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    let mode:=lift (texActualR6MovingSaverModeMaterial 0 W)
    let _target:=lift (if jSlot+2=2^u then texActualR6MovingIncomingModeMaterial 0 W else texActualR6MovingSaverModeMaterial 0 W)
    let Aobs:=fun w=>consumedPackedKeepB X.A.ha0 (texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive w)
    let _Bobs:=texActualHeaderDigitObserveMaterial X.B.hd X.B.hr gr
    let State:=TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q (10*BSize^5+1) 1 k g))
      (TexTwoTapeOriginalWord A BSize) (OriginalPaperParallelAction k (Fin g))
    let headerObserve:=fun w:Option (TexTwoTapeOriginalWord A BSize)=>match w with
      | some (.inr y)=>some (token y,first y,last y)
      | _=>none
    ∀ (parent x:Configuration Q A BSize)(parentCoin:Nat)(parentLatch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
      (reference:Configuration Q A BSize)(referenceB:Int→Fin BSize),
    let referenceA:=reference.tapeA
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
    let H:=W0+Int.ofNat (6*m)
    let fitMode:=lift (texActualR6MovingFitModeMaterial 0 W rfl ⟨0,Nat.mul_pos (by decide:0<90) (Nat.succ_pos (k-1))⟩)
    TexActualMovingReturnedPhysicalStageMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank
      fitMode true A2 W0 Bc B0 ALo m u e jSlot K pack.returnPaid center sign used pack.logicalOut x pack.resumed pack.out →
    (∀z,z<A2∨A2+Int.ofNat (K*m)≤z → pack.out.tapeA z=x.tapeA z) →
    (∀z,rulerLowBit (unitRulerBits (nav (pack.out.tapeA z)))=rulerLowBit (unitRulerBits (nav (referenceA z)))) →
    (∀z,A1≤z → z<A1+Int.ofNat (K*L) → texActualRetainedOriginReadMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive (pack.out.tapeA z)=decide (z=A1)) →
    (∀z,Bp≤z → z≤Bc-2 → guide (pack.out.tapeB z)=decide (z=Bp)) →
    (∀z,W0≤z → z≤Bc-2 → z≠saved → texEpochRecordLeftRead X.C.hPositive (pack.out.tapeB z)=decide (z=W0)) →
    ∀ head:Fin k→Nat,
    let low:=fun w:Fin A=>rulerLowBit (texActualDetectorFixedShortRead X.C.pPositive X.A.ha X.A.hA w)
    let high:=fun w:Fin A=>rulerHighBit (texActualDetectorFixedShortRead X.C.pPositive X.A.ha X.A.hA w)
    let fitBank:=texActualR6MovingFitBankMaterial hk X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E low high
    let fitBase:=phaseSpliceView (0:Fin 90) pack.out
    let fitCost:=fun l:Fin k=>texOriginalActualFitLanePaid m (used l)
    let fitPaid:=texActualLaneClockMaterial fitCost k
    let fitOut:=run fitBank (texActualFixedLanePrefixSeedMaterial fitBase (k-1)) fitPaid
    let tested:=phaseSpliceView (texOriginalActualFitStickyLaunch false) fitOut
    texOriginalActualFitPrefixFailed m used head k=false →
    (∀ l,head l≤6*m) →
    (∀ l i,i≤6*m→(texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E
      (stationarySlotOld gr (pack.out.tapeB (W0+Int.ofNat i))) l).2=decide (i=head l)) →
    (∀ l,(2*m+used l≤head l∧head l≤4*m+used l)↔
      (texActualSignedShiftedCenterMaterial center sign used l-Int.ofNat m≤pack.logicalOut.head l∧
       pack.logicalOut.head l≤texActualSignedShiftedCenterMaterial center sign used l+Int.ofNat m)) →
    TexActualSignedWindowChartMaterial W0 m center sign
      (fun w l=>(texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E (stationarySlotOld gr w) l).1)
      (fun w l=>(texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E (stationarySlotOld gr w) l).2) fitBase pack.logicalOut →
    (∀ l i,i<m→texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E
      (stationarySlotOld gr (pack.out.tapeB (saved+Int.ofNat i))) l=
      (if i<used l then (texEpochIncomingSlotDatum X.C.pPositive X.C.E (x.tapeA (A2+Int.ofNat i)) l).1 else X.blank,decide (i<used l))) →
    (∀ z,W0≤z→z≤Bc-1→guide (pack.out.tapeB z)=decide (z=Bc-1)) →
    (∀ z,W0≤z→z≤W0+Int.ofNat (8*m)→texEpochLaneGuideRead X.C.D X.C.hPositive (pack.out.tapeB z) (Fin.last k)=decide (z=H)) →
    (∀ z,W0≤z→z≤H→texEpochRecordLeftRead X.C.hPositive (pack.out.tapeB z)=decide (z=W0)) →
    (∀ i≤m+1,texEpochRecordLeftRead X.C.hPositive (pack.out.tapeB (H+Int.ofNat i))=decide (i=m+1)) →
    TexActualDetectorFitPrefixChart X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E A2 W0 m used head fitBase k tested →
    ∃ (y:State×TexActualVirtualRecordMaterial k g)
      (d:TexActualCausalFrameSlotDatumMaterial (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) (Fin k→Fin g)),
      TexActualCausalParentPhysicalEdgeMaterial P source coins stationaryB D0 L fence
        (TexActualWrappedFrameAtReturned returned A1 Bp) read marked epochStart price e row (arity s) jSlot
        (liveState,logical) y d ∧
      d.prePaid+2+d.postPaid≤(8*blocks+3*K+122+k*(221+2*blocks+4*k))*m ∧
      TexActualSelectedCompleteFixedMovingLiveRelationMaterial X hk K s source A1 Bp parentLogical parentOrdinal parentCursor
        origin sign used trail referenceA referenceB fence (jSlot+1) y :=by
  intro a b A BSize W pos close Q S P raw base U V read marked gr recordLeft lift returned token first last workHigh permanentA stationaryB zero entry peek
    blocks L e m u jSlot ordinary center ordinal cursor A2 D0 W0 Bc B0 ALo saved guide nav mode target Aobs Bobs State headerObserve
    parent x parentCoin parentLatch reference referenceB referenceA originState liveState fence parentInput insideA insideB currentFence priorRun prior
    pack preBill returnBill callerOne retB H fitMode stage retOff retLow retHome retRawHome retLeft head low high fitBank fitBase fitCost fitPaid fitOut tested
    passed headCap marks criterion oldChart savedOut baseRight baseWall baseLeft baseSavedLeft fitChart
  have aRect:=parentInput.2.2.2.2.2.2.2.1
  have bRect:=parentInput.2.2.2.2.2.2.2.2
  have measured:=texActualSelectedCompleteFixedMovingSuccessfulAdvanceMaterial X hk K source coins s n positive Kroom more A1 Bp
    origin sign used trail parentLogical logical pack.logicalOut cursor pack.semanticRows pack.actual pack.ord pack.co pack.cur pack.lat
    ownsA ownsB writesA writesB reference x pack.resumed pack.out referenceB pack.returnPaid
    prior stage retOff retLow retHome retB retRawHome retLeft aRect bRect head passed headCap marks criterion oldChart savedOut baseRight baseWall baseLeft baseSavedLeft fitChart
  obtain ⟨out,tailPaid,fitClock,shiftClock,successClock,decisionClock,outEq,tailDate,fitBill,shiftBill,successBill,decisionBill,work,nextHistory,obs⟩:=measured
  have edge:=texActualSelectedCompleteFixedMovingSuccessEdgeWithLiveNextMaterial X hk K source coins
    s epochStart row price parentOrdinal coin parentCursor latch n positive Kroom more A1 Bp parentLogical logical origin sign used trail
    ownsA ownsB writesA writesB parent x parentCoin parentLatch referenceA referenceB parentInput insideA insideB currentFence priorRun prior
    pack preBill returnBill callerOne retB out tailPaid fitClock shiftClock successClock decisionClock outEq tailDate fitBill shiftBill successBill decisionBill work nextHistory obs
  obtain ⟨d,physical,bill,live⟩:=edge
  exact ⟨_,d,physical,bill,live⟩

end TwoTapes.Physical.Preparation
