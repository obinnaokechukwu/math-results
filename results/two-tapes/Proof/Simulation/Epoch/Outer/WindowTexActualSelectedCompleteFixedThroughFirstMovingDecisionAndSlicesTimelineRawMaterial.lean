module
public import WindowTexActualSelectedCompleteFixedFirstDecisionSlicesTimelineRawOutputMaterial
public import WindowTexActualSelectedCompleteFixedFirstDecisionAtCostMaterial
public import WindowTexActualSelectedEnlargedCompleteCoreThroughInitialAllLanesCounterNavMaterialAndSlicesAndShelfAndTimelineAndClocks
public import WindowTexActualEnlargedRecursiveStartupGrantsFromFrameInputMaterial
public import WindowTexActualFirstDecisionMountedTailJoinMaterial
public import WindowTexActualSelectedFirstCuePacketCorrectedReadyDecisionLocalCostMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- One actual chosen measured first-decision tail on the once-chosen
finite alphabet and fixed full controller. Named S/P avoid expanding
the entire previous selected telescope. No new physical run assumed. -/
theorem texActualSelectedCompleteFixedThroughFirstMovingDecisionAndSlicesTimelineRawMaterial {k g K:Nat}{OA:Type}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (s epochStart row price:Nat) (positive:0<s) (Kroom:8≤K) (A1 Bp:Int)
    (logical:TexActualVirtualRecordMaterial k g) (ordinal coin cursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (permanentA:Option (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA X.C.p (TexActualEpochBaseAMaterial X.C.perm X.C.guides))
      (TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p (UnitRulerB X.base)))→OA)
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
    let _S:=texActualSelectedCompleteFixedDecodedSentinelChoiceMaterial X hk K
    let P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) X.A.ha X.B.hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec X.A.hA X.C.pPositive X.B.hB X.C.pPositive X.B.hd X.B.hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base X.C.hPositive)
    let V:=texNestedChildRecordView X.C.pPositive (⟨fun d l=>(X.C.E d l).1,fun d l=>(X.C.E d l).2⟩ : TexStationaryRecordView X.C.p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    let recordLeft:=texEpochRecordLeftRead X.C.hPositive
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let gr:=texEpochRecordGuidePos X.C.hPositive
    let high:=fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead X.A.ha X.A.hA X.C.pPositive (stationarySlotOld (by decide:0<2) w)))
    let stationaryB:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive
    let readEnd:=fun w:Fin BSize=>stationaryTaggedSlotLast (unitRulerOld X.B.hd (unitRulerOld X.B.hh (unitRulerOld X.B.hr (stationarySlotOld gr w))))
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let entry:=lift (texActualR6PreparedModeMaterial 0 W)
    let returned:=lift (texActualR6ReturnedModeMaterial 0 W)
    let _cueMode:=lift (texActualR6FirstOrderEntryMaterial 0 W (texActualFirstOrderAllLaneRoomMaterial k hk))
    let _readyMode:=lift (texActualR6MovingFirstReadyModeMaterial 0 W)
    let _target:=lift (if 1+1=2^texShortScale s then texActualR6MovingIncomingModeMaterial 0 W else texActualR6MovingSaverModeMaterial 0 W)
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let _u:=texShortScale s
    let _Bc:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+10+2)*m)
    ∀ (c:Configuration Q A BSize),
    let _start:=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) c (0:Fin 1) ordinal coin cursor latch
    (∀ exponent ix,exponent<s→∀ (Ac Bchild:Int)(x:Configuration Q A BSize)(lg:TexActualVirtualRecordMaterial k g)
      (virt:Fin 1)(o co cur:Nat)(lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))),
      TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart ix exponent K (k+10+15)
        Ac Bchild x lg o cur ownsA ownsB writesA writesB →
      (∀ i≤4*2^exponent,readEnd (x.tapeB (Bchild+Int.ofNat exponent+Int.ofNat i))=(if i=4*2^exponent then (1:Fin 2) else 0)) →
      (∀ i≤4*2^exponent,recordLeft (x.tapeB (Bchild+Int.ofNat exponent+Int.ofNat i))=decide (i=0)) →
      TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
        epochStart price ix exponent K (k+10+15) Ac Bchild x lg virt o co cur lat ownsA ownsB) →
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row s K (k+10+15) A1 Bp c logical ordinal cursor ownsA ownsB writesA writesB →
    (∀ i≤4*L,readEnd (c.tapeB (Bp+Int.ofNat s+Int.ofNat i))=(if i=4*L then (1:Fin 2) else 0)) →
    (∀ i≤4*L,recordLeft (c.tapeB (Bp+Int.ofNat s+Int.ofNat i))=decide (i=0)) →
    TexActualSelectedCompleteFixedFirstDecisionSlicesTimelineRawOutputMaterial (K:=K) X hk source coins s epochStart row price positive Kroom
      A1 Bp logical ordinal coin cursor latch permanentA ownsA ownsB writesA writesB c :=by
  intro a b A BSize W pos close Q S P raw base U V read marked recordLeft token first last gr high stationaryB readEnd lift
    zero entry returned cueMode readyMode target L e m u Bc c start ih input endChart leftChart
  let hs:0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)):=Nat.mul_pos (Nat.mul_pos X.B.hb (by decide)) (by decide)
  let old:Table 0 A BSize:=fun i=>Fin.elim0 i
  let rest:=texActualSelectedCompleteFixedCoreFallbackMaterial (texActualR6CoreExtraMaterial W) A BSize
  let T:=texActualSelectedCompleteFixedEpochBanksChoiceMaterial X
  let rootEntry:=texActualR6PreparedModeMaterial 0 W
  have grants:=
    texActualEnlargedRecursiveStartupGrantsFromFrameInputMaterial zero entry high token first last U V source epochStart row s K positive Kroom A1 Bp c logical ordinal cursor
      ownsA ownsB writesA writesB input
  have countA:=grants.1
  have countB:=grants.2.1
  have countHead:=grants.2.2.1
  have stripe:=grants.2.2.2.1
  have shelf:=grants.2.2.2.2.1
  have scratchHead:=grants.2.2.2.2.2.1
  have deposit:=grants.2.2.2.2.2.2.1
  have short:=grants.2.2.2.2.2.2.2.1
  have arith:=grants.2.2.2.2.2.2.2.2.1
  have nav:=grants.2.2.2.2.2.2.2.2.2.1
  have space:=grants.2.2.2.2.2.2.2.2.2.2.1
  have guide:=grants.2.2.2.2.2.2.2.2.2.2.2
  have initial:=texActualSelectedEnlargedCompleteCoreThroughInitialAllLanesCounterNavMaterialAndSlicesAndShelfAndTimelineAndClocks (q:=0) (K:=K)
    X.C.hPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr hs X.B.hinner
    X.C.D X.C.E hk Kroom source coins s epochStart row price positive A1 Bp logical ordinal coin cursor latch
    ownsA ownsB writesA writesB writesA writesB writesB writesB writesB writesB writesA writesB
    old rest T rootEntry X.blank X.coldB permanentA c ih input countA countB countHead stripe shelf scratchHead deposit short arith nav space guide endChart leftChart
  unfold TexActualSelectedFirstCueCounterNavMountedOutputMaterialAndSlicesAndShelfAndTimelineAndClocks at initial
  let pack:=Classical.choose initial
  have fields:=Classical.choose_spec initial
  have dChart:=fields.1
  have binding:=fields.2.1
  have rawEvidence:=fields.2.2.1
  have rightTag:=fields.2.2.2.1
  have mountedNav:=fields.2.2.2.2.2.1
  have navChart:=fields.2.2.2.2.2.2.1
  have marks:=fields.2.2.2.2.2.2.2.1.1
  have value:=fields.2.2.2.2.2.2.2.1.2
  have acquired:=fields.2.2.2.2.2.2.2.2.1
  have timeline:=fields.2.2.2.2.2.2.2.2.2
  have lowChart (j:Nat)(hj:j<2^u)(t:Nat)(ht:t<K*m):
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
        (pack.cue.tapeA (A1+Int.ofNat (j*(K*m)+t)))))=decide (t=0):=(navChart j hj t ht).1
  have costExists:=texActualSelectedFirstCuePacketCorrectedReadyDecisionLocalCostExistsMaterial X.C.pPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
    X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E hk (⟨0,hk⟩:Fin k) X.blank
    S P source coins epochStart price row s K A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode readyMode
    ownsA ownsB writesA writesB pack positive Kroom binding lowChart rightTag marks value mountedNav
  let cost:=Classical.choose costExists
  have localRun:=Classical.choose_spec costExists
  have result:=texActualSelectedCompleteFixedFirstDecisionAtCostMaterial (K:=K) X hk source coins s epochStart row price A1 Bp logical ordinal cursor
    ownsA ownsB writesA writesB start pack cost localRun
  unfold TexActualSelectedCompleteFixedFirstDecisionSlicesTimelineRawOutputMaterial
  exact ⟨pack,cost,result,dChart,binding,navChart,rightTag,acquired,localRun,rawEvidence,timeline⟩

end TwoTapes.Physical.Preparation
