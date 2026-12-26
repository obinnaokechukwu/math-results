module
public import WindowTexActualMovingAttainedPreChildPacketMaterial
public import WindowTexActualSelectedEnlargedCompleteCoreMovingChildCallerFromReceiptMaterial
public import WindowTexActualSelectedEnlargedCompleteCoreAnyMovingEarnedFromMeasuredWithCallerRowsMaterial
public import WindowTexActualSelectedEnlargedCompleteCoreAnyMovingEarnedPhysicalFromPacketMaterial
public import WindowTexActualSelectedEnlargedCompleteCoreAnyMovingReturnPacketFromEarnedThinMaterial
public import WindowTexActualMovingMountedReturnPacketMaterial
public import WindowTexActualMovingReturnedHistoryCustodyMaterial
public import WindowTexActualMovingReturnedParentBHistoryMaterial
public import WindowTexActualMovingReturnChildHeaderAndColumnsMaterial
public import WindowTexActualMovingEarnedCallerPacketMaterial
public import WindowTexActualMovingPhysicalInputMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- One actual moving slot, using the genuine local inlet and
one actual smaller enriched I4; the same chosen child's code2
two-row caller is followed by the actual fixed moving return.
The receipt keeps actual causal work/event/tree, original
physical prefix observations and the actual detector/last stage.
No independently selected future state. -/
theorem texActualSelectedEnlargedCompleteCoreAnyMovingReturnedPrefixFromAttainedMaterial {q a b p h g k K opening closing:Nat}{OA:Type}
    (hg:0<h) (ha0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA:0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs:0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner:0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (D:(Fin (k+1)→Bool)≃Fin h) (enc:Fin p≃(Fin k→Fin g×Bool)) (hk:0<k)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (epochStart price row parentOrdinal coin parentCursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (s jSlot:Nat) (positive:0<s) (Kroom:8≤K) (liveSlot:jSlot<2^texShortScale s) (_moving:0<jSlot) (A1 Bp:Int)
    (parentLogical logical:TexActualVirtualRecordMaterial k g) (head:Fin k→Nat) (center:Fin k→Int) (sign:Fin k→Bool) (used:Fin k→Nat)
    (ordinary:Bool)
    (permanentA:Option (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))→OA)
    (ownsA ownsB writesA writesB:Int→Prop) :
    let blocks:=k+10
    let allLanes:=k*(315+2*k)+10
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let A:=2*TexSelectedAllocatorFullA p a
    let BSize:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial opening closing+1
    ∀ (old:Table q A BSize)
      (baseRest:Fin (texActualR6CoreExtraMaterial W)→Fin A→Fin BSize→Instruction (q+texActualR6CoreExtraMaterial W) A BSize)
      (T:TexActualEpochGlobalPhaseTablesMaterial A BSize opening closing)
      (rootEntry:Fin (q+texActualR6CoreExtraMaterial W)) (blank:Fin g) (blankWord:Fin BSize)
      (parent x:Configuration Q A BSize),
    let allocatorStop:=texActualR6EnlargedSelectedStartupStopMaterial blocks K k (texOriginalActualMovingFullReturnCount K k+20)
      (texActualDetectorAllFitCount k) (texOriginalActualAllSuccessfulShiftCount k) (112+(k+116)*(k-1+1)) allLanes ingress
    let home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hp
    let rootLow:=texActualSelectedStartupSlotLowMaterial hN hw ha hA hp
    let workHigh:=fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide:0<2) w)))
    let gr:=texEpochRecordGuidePos hg
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    let stationaryB:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp h0 hc hb hB hd hh hr hg
    let recordLeft:=texEpochRecordLeftRead hg
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let put:=texActualSharedUnitPutMaterial hp hd hh hr gr enc
    let unit:=texActualEpochFixedUnitBankMaterial (a:=A) blank read put
    let launch:=texActualEpochFixedUnitLaunchMaterial blankWord
    let core:=texActualSelectedEnlargedCompleteCueCoreMaterial (K:=K) hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner D enc hk blank old baseRest
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let zero:=lift (texActualR6ZeroModeMaterial q W)
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let entry:=lift (texActualR6PreparedModeMaterial q W)
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize h) (TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) gr
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let S:=texActualEpochSentinelTableMaterial core code token T (texActualR6PeekModeMaterial q W)
      rootEntry (texActualR6ZeroModeMaterial q W) prod live done home rootLow
    let P:=texUnitSplitOriginalProgram S zero returned launch workHigh unit
    let ordinal:=parentOrdinal+jSlot*2^texShortExponent s
    let cursor:=parentCursor+jSlot*2^texShortExponent s
    let _wrap (z:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) z (0:Fin 1) ordinal coin cursor latch
    let _Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins

    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let A2:=A1+Int.ofNat (jSlot*(K*m))
    let W0:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let _H:=W0+Int.ofNat (6*m)
    let Bc:=W0+Int.ofNat ((blocks+2)*m)
    let u:=texShortScale s
    let B0:=W0+Int.ofNat (((blocks+1)*m)-1)
    let ALo:=Bc-2-Int.ofNat (u-1)
    let _F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    let _loB:=fun w:Fin BSize=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let _hiB:=fun w:Fin BSize=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let peek:=lift (texActualR6PeekModeMaterial q W)
    let _resume:=lift (texActualR6CoreModeMaterial q W 10 (⟨0,by change 0<texOriginalActualMovingFullReturnCount K k+20; exact Nat.zero_lt_succ (_+19)⟩:Fin W.movingCopy))
    let _saved:=W0+Int.ofNat (7*m+1)
    let _Hdr:=texActualLateMovingFullHeaderWriterMaterial hd hr gr
    let _guide:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
    let _nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    TexActualRecursiveFrameInputMaterial zero entry workHigh token first last U V source epochStart row s K (blocks+15)
      A1 Bp parent parentLogical parentOrdinal parentCursor ownsA ownsB writesA writesB →
    TexActualMovingPhysicalInputMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg D enc
      (lift (if ordinary then texActualR6MovingSaverModeMaterial q W else texActualR6MovingIncomingModeMaterial q W))
      ordinary A2 W0 Bc B0 ALo m u e jSlot logical head used center sign x →
    ∀ (pre:TexActualMovingAttainedPreChildPacketMaterial S P source coins zero entry returned workHigh token first last U V
      read marked permanentA stationaryB recordLeft (texEpochIncomingSlotProtected hp) epochStart price row s jSlot e K (blocks+15)
      A2 W0 Bc x logical ordinal coin cursor latch ownsA ownsB writesA writesB),
    TexActualMovingAttainedPreChildPhysicalMaterial h0 hc hb hp hB hd hh hr hg D enc blank
      A2 W0 Bc m ordinary used head center sign logical x pre.child →
    ∃ packet:TexActualMovingCausalPrefixPacketMaterial S P source coins epochStart price row (arity s) jSlot e K (blocks+15)
      A2 W0 Bc read marked permanentA (texEpochIncomingSlotProtected hp)
      (fun w=>consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)) ownsA ownsB
      x (0:Fin 1) ordinal coin cursor latch logical,
    packet.prePaid=pre.prePaid ∧ packet.child=pre.child ∧
    TexActualMovingReturnedPhysicalStageMaterial ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D enc blank
      (if jSlot+1=2^u then lift (texActualR6MovingLastEntryMaterial q W rfl)
        else lift (texActualR6MovingFitModeMaterial q W rfl ⟨0,Nat.mul_pos (by decide:0<90) (Nat.succ_pos (k-1))⟩))
      ordinary A2 W0 Bc B0 ALo m u e jSlot K packet.returnPaid center sign used packet.logicalOut x packet.resumed packet.out ∧
    (∀ z,z<A2∨A2+Int.ofNat (K*m)≤z → packet.resumed.tapeA z=x.tapeA z) ∧
    (∀ z,z<Bc → packet.resumed.tapeB z=pre.child.tapeB z) ∧
    run S packet.finish 1=⟨peek,packet.finish.tapeA,packet.finish.tapeB,A2,Bc-1⟩ :=by
  intro blocks allLanes ingress W A BSize Q old baseRest T rootEntry blank blankWord parent x allocatorStop home rootLow workHigh gr raw base U V
    read marked stationaryB recordLeft token first last put unit launch core lift zero returned entry code prod live done S P ordinal cursor wrap Work
    L e m A2 W0 H Bc u B0 ALo F loB hiB peek resume saved Hdr guide nav parentInput initial pre physical

  have earnedResult:=texActualSelectedEnlargedCompleteCoreAnyMovingEarnedFromMeasuredWithCallerRowsMaterial (K:=K)
    hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner D enc hk source coins epochStart price row parentOrdinal coin parentCursor latch
    s jSlot positive Kroom liveSlot A1 Bp parentLogical logical head center sign used ordinary permanentA ownsA ownsB writesA writesB
    old baseRest T rootEntry blank blankWord parent x parentInput initial pre physical
  let earned:=Classical.choose earnedResult
  have er:=(Classical.choose_spec earnedResult).1
  have callerOne:=(Classical.choose_spec earnedResult).2
  have phys:=texActualSelectedEnlargedCompleteCoreAnyMovingEarnedPhysicalFromPacketMaterial (K:=K)
    hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner D enc hk source coins epochStart price row parentOrdinal coin parentCursor latch
    s jSlot positive Kroom liveSlot A1 Bp parentLogical logical head center sign used ordinary permanentA ownsA ownsB writesA writesB
    old baseRest T rootEntry blank blankWord parent x parentInput initial pre physical earned er.1 er.2.2.1 er.2.2.2.1 er.2.2.2.2.1 er.2.2.2.2.2.1 er.2.2.2.2.2.2
  have returnedResult:=texActualSelectedEnlargedCompleteCoreAnyMovingReturnPacketFromEarnedThinMaterial (K:=K)
    hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner D enc hk source coins epochStart price row parentOrdinal coin parentCursor latch
    s jSlot positive Kroom liveSlot A1 Bp parentLogical logical head center sign used ordinary permanentA ownsA ownsB writesA writesB
    old baseRest T rootEntry blank blankWord parent x parentInput initial earned phys.1
  let ret:=Classical.choose returnedResult
  have stage:=Classical.choose_spec returnedResult
  let mode:=if jSlot+1=2^u then lift (texActualR6MovingLastEntryMaterial q W rfl)
    else lift (texActualR6MovingFitModeMaterial q W rfl ⟨0,Nat.mul_pos (by decide:0<90) (Nat.succ_pos (k-1))⟩)
  have strictB (z:Int)(lo:z<Bc):earned.resumed.tapeB z=pre.child.tapeB z:=er.2.2.2.2.1 z (Or.inl lo)
  let packet:=texActualMovingCausalPrefixPacketOfEarnedAndReturnMaterial S P source coins epochStart price row (arity s) jSlot e K (blocks+15)
    A2 W0 Bc read marked permanentA (texEpochIncomingSlotProtected hp) (fun w=>consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    ownsA ownsB x (0:Fin 1) ordinal coin cursor latch logical earned ret
  exact ⟨packet,er.2.1,er.1,stage,phys.2,strictB,callerOne⟩

end TwoTapes.Physical.Preparation
