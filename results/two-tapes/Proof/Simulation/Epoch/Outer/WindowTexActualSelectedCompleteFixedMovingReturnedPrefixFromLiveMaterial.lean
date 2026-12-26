module
public import WindowTexActualSelectedEnlargedCompleteCoreAnyMovingCausalPrefixMaterial
public import WindowTexActualSelectedCompleteFixedDecodedProgramChoiceMaterial
public import WindowTexActualMovingLiveHistoryFullReferenceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- One actual compact common moving return, using the literal fixed
selected program, current reached live History and one strict smaller
actual recursive call. The output is the same physical child and
actual returned detector/last cut, never a separately elected trace. -/
theorem texActualSelectedCompleteFixedMovingReturnedPrefixFromLiveMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g)(hk:0<k)(K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))(coins:CoinTable)
    (s epochStart row price parentOrdinal coin parentCursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (n:Nat)(positive:0<s)(Kroom:8≤K)(A1 Bp:Int)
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
    let recordLeft:=texEpochRecordLeftRead X.C.hPositive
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
    let nav:=texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    let mode:=lift (if ordinary then texActualR6MovingSaverModeMaterial 0 W else texActualR6MovingIncomingModeMaterial 0 W)
    ∀ (parent x:Configuration Q A BSize)(referenceA:Int→Fin A)(referenceB:Int→Fin BSize),
    (∀ exponent ix,exponent<s → ∀ (Ac Bchild:Int) (c:Configuration Q A BSize) (lg:TexActualVirtualRecordMaterial k g)
      (virtual:Fin 1) (o co cur:Nat) (lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))),
      TexActualRecursiveFrameInputMaterial zero entry workHigh token first last U V source epochStart ix exponent K (blocks+15)
        Ac Bchild c lg o cur ownsA ownsB writesA writesB →
      (∀ i≤4*2^exponent,stationaryTaggedSlotLast (unitRulerOld X.B.hd (unitRulerOld X.B.hh (unitRulerOld X.B.hr
        (stationarySlotOld gr (c.tapeB (Bchild+Int.ofNat exponent+Int.ofNat i))))))=(if i=4*2^exponent then (1:Fin 2) else 0)) →
      (∀ i≤4*2^exponent,recordLeft (c.tapeB (Bchild+Int.ofNat exponent+Int.ofNat i))=decide (i=0)) →
      TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
        epochStart price ix exponent K (blocks+15) Ac Bchild c lg virtual o co cur lat ownsA ownsB) →
    TexActualRecursiveFrameInputMaterial zero entry workHigh token first last U V source epochStart row s K (blocks+15)
      A1 Bp parent parentLogical parentOrdinal parentCursor ownsA ownsB writesA writesB →
    TexActualMovingLiveHistoryFullReferenceMaterial X.A.ha0 X.C.pPositive X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank
      mode A1 Bp D0 W0 Bc B0 ALo K L m u e n parentLogical logical origin sign used trail referenceA referenceB x →
    ∃ packet:TexActualMovingCausalPrefixPacketMaterial S P source coins epochStart price row (arity s) jSlot e K (blocks+15)
      A2 W0 Bc read marked permanentA (texEpochIncomingSlotProtected X.C.pPositive)
      (fun w=>consumedPackedKeepB X.A.ha0 (texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive w)) ownsA ownsB
      x (0:Fin 1) ordinal coin cursor latch logical,
    (∃ savePaid incomingPaid entryPaid:Nat,packet.prePaid=savePaid+incomingPaid+entryPaid ∧ savePaid≤k*(6*m+3) ∧ incomingPaid≤k*(44*m+2*k+10) ∧ entryPaid≤(blocks+24)*m) ∧
    TexActualMovingReturnedPhysicalStageMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank
      (if jSlot+1=2^u then lift (texActualR6MovingLastEntryMaterial 0 W rfl)
        else lift (texActualR6MovingFitModeMaterial 0 W rfl ⟨0,Nat.mul_pos (by decide:0<90) (Nat.succ_pos (k-1))⟩))
      ordinary A2 W0 Bc B0 ALo m u e jSlot K packet.returnPaid center sign used packet.logicalOut x packet.resumed packet.out ∧
    (∀ z,z<A2∨A2+Int.ofNat (K*m)≤z → packet.out.tapeA z=x.tapeA z) ∧
    (∀ z,rulerLowBit (unitRulerBits (nav (packet.out.tapeA z)))=rulerLowBit (unitRulerBits (nav (referenceA z)))) ∧
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → texActualRetainedOriginReadMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive (packet.out.tapeA z)=decide (z=A1)) ∧
    (∀ z,z<W0 → packet.out.tapeB z=x.tapeB z) ∧
    (∀ z,Bp≤z → z≤Bc-2 → guide (packet.out.tapeB z)=decide (z=Bp)) ∧
    (∀ z,W0≤z → z≤Bc-2 → z≠saved → texEpochRecordLeftRead X.C.hPositive (packet.out.tapeB z)=decide (z=W0)) ∧
    (ordinary=false→∀ z,W0≤z → z≤Bc-2 → texEpochRecordLeftRead X.C.hPositive (packet.out.tapeB z)=decide (z=W0)) ∧
    run S packet.finish 1=⟨peek,packet.finish.tapeA,packet.finish.tapeB,A2,Bc-1⟩ :=by
  intro a b A BSize W pos close Q S P raw base U V read marked gr recordLeft lift returned token first last workHigh permanentA stationaryB zero entry peek
    blocks L e m u jSlot ordinary center ordinal cursor A2 D0 W0 Bc B0 ALo saved guide nav mode parent x referenceA referenceB ih parentInput history
  let hs:0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)):=Nat.mul_pos (Nat.mul_pos X.B.hb (by decide)) (by decide)
  let old:Table 0 A BSize:=fun q=>Fin.elim0 q
  let rest:=texActualSelectedCompleteFixedCoreFallbackMaterial (texActualR6CoreExtraMaterial W) A BSize
  let T:=texActualSelectedCompleteFixedEpochBanksChoiceMaterial X
  obtain ⟨head,initial⟩:=history.inlet
  exact texActualSelectedEnlargedCompleteCoreAnyMovingCausalPrefixMaterial (K:=K)
    X.C.hPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr hs X.B.hinner X.C.D X.C.E hk
    source coins epochStart price row parentOrdinal coin parentCursor latch s jSlot positive Kroom history.live (by dsimp only [jSlot]; omega) A1 Bp
    parentLogical logical head center sign used ordinary permanentA ownsA ownsB writesA writesB
    old rest T (texActualR6PreparedModeMaterial 0 W) X.blank X.coldB parent x ih parentInput initial
    referenceA history.referenceLow history.navAll history.home history.rawHome history.wholeLeft

end TwoTapes.Physical.Preparation
