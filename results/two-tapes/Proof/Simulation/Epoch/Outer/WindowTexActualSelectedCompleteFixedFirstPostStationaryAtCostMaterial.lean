module
public import WindowTexActualSelectedCompleteFixedDecodedProgramChoiceMaterial
public import WindowTexActualSelectedCompleteFixedFirstDecisionAtCostMaterial
public import WindowTexActualFirstPostStationaryEndpointCustodyMaterial
public import WindowTexActualSelectedEnlargedCue79MirrorDigitsFromInputReceiptMaterial
public import WindowTexActualSelectedFirstCuePacketCorrectedReadyDecisionLocalCostMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- One actual chosen measured first-decision tail on the once-chosen
finite alphabet and fixed full controller. Named S/P avoid expanding
the entire previous selected telescope. No new physical run assumed. -/
theorem texActualSelectedCompleteFixedFirstPostStationaryAtCostMaterial {k g K:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (s epochStart row price:Nat) (positive:0<s) (Kroom:8≤K) (A1 Bp:Int)
    (logical:TexActualVirtualRecordMaterial k g) (ordinal cursor:Nat)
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
    let recordLeft:=texEpochRecordLeftRead X.C.hPositive
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let returned:=lift (texActualR6ReturnedModeMaterial 0 W)
    let cueMode:=lift (texActualR6FirstOrderEntryMaterial 0 W (texActualFirstOrderAllLaneRoomMaterial k hk))
    let readyMode:=lift (texActualR6MovingFirstReadyModeMaterial 0 W)
    let _target:=lift (if 1+1=2^texShortScale s then texActualR6MovingIncomingModeMaterial 0 W else texActualR6MovingSaverModeMaterial 0 W)
    ∀ (start:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q (10*BSize^5+1) 1 k g))
      (TexTwoTapeOriginalWord A BSize) (OriginalPaperParallelAction k (Fin g)))
      (pack:TexActualSelectedFirstCueParentPacketMaterial X.C.pPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
        X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E (⟨0,hk⟩:Fin k) X.blank
        S P source coins epochStart price row s K (k+10) A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode ownsA ownsB writesA writesB)
      (cost:Fin k→Nat),
    TexActualSelectedFirstCuePacketCorrectedReadyDecisionLocalCostMaterial X.C.pPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E hk (⟨0,hk⟩:Fin k) X.blank
      S P source coins epochStart price row s K A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode readyMode
      ownsA ownsB writesA writesB pack cost →
    TexActualSelectedFirstCueLocalBindingMaterial hk X.C.D X.C.hPositive X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.A.hN X.A.hw X.A.ha X.A.hA X.B.hd X.B.hh X.B.hr X.C.E
      pack.reset pack.cue s (k+10) Bp →
    ∀ parent:Configuration Q A BSize,
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let scale:=texShortScale s
    let Dp:=Bp+Int.ofNat s
    let H:=Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m)
    let Bc:=Dp+Int.ofNat (4*L+1+(k+10+2)*m)
    let ALo:=Bc-2-Int.ofNat (scale-1)
    Dp+Int.ofNat (4*L)<ALo →
    let observe:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive
    (∀i≤4*L,observe (some (.inr (pack.reset.tapeB (Dp+Int.ofNat i))))=observe (some (.inr (parent.tapeB (Dp+Int.ofNat i))))) →
    let lanePaid:=texActualLaneClockMaterial cost (k-1+1)+((4*L+1)+(m+m)+(K*m+1))
    let ready:=run S pack.cue lanePaid
    let pPaid:=(5*m+1)+1+((Bc-1)-H).toNat+1+1
    let rPaid:=((Bc-2)-H).toNat+1+1
    let readyPaid:=pPaid+3*m+(4*m+2+4*m+1)+rPaid
    let d:=((Bc-1)-H).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+scale
    let decisionPaid:=1+d+rPaid
    let tailPaid:=readyPaid+decisionPaid
    let out:=run S ready tailPaid
    (∀i≤4*L,observe (some (.inr (out.tapeB (Dp+Int.ofNat i))))=observe (some (.inr (parent.tapeB (Dp+Int.ofNat i))))) ∧
    (∀i≤4*L,recordLeft (out.tapeB (Dp+Int.ofNat i))=decide (i=0)) :=by
  intro a b A BSize W pos close Q S P raw base U V read marked recordLeft lift returned cueMode readyMode _target start pack cost fields
    binding parent L e m scale Dp H Bc ALo separate observe resetHeld lanePaid ready pPaid rPaid readyPaid d decisionPaid tailPaid out
  let gr:=texEpochRecordGuidePos X.C.hPositive
  have localCue:=texActualSelectedEnlargedCue79MirrorDigitsFromInputReceiptMaterial (K:=K)
    hk X.C.D X.C.hPositive X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.hd X.B.hh X.B.hr X.C.E
    (phaseSpliceView (0:Fin 3) pack.reset) rfl s (k+10) positive Kroom Bp logical pack.reached.tapeB ownsA ownsB writesA writesB pack.inputCue
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,cueStation,_⟩:=localCue
  have cueHeld : ∀z,(texActualSharedUnitStationaryObserverMaterial X.C.pPositive X.B.hd X.B.hh X.B.hr gr (pack.cue.tapeB z)).2=
      (texActualSharedUnitStationaryObserverMaterial X.C.pPositive X.B.hd X.B.hh X.B.hr gr (pack.reset.tapeB z)).2 := by
    intro z
    rw [binding.1]
    exact (cueStation z).2.1
  have mounted:=texActualSelectedCompleteFixedFirstDecisionAtCostMaterial X hk source coins s epochStart row price A1 Bp
    logical ordinal cursor ownsA ownsB writesA writesB start pack cost fields
  have costReceipt:=fields.1
  obtain ⟨_,_,_,inv,_,_,_,laneB,_,_,_,_,globalB,_,_,_,_⟩:=costReceipt
  have both (i:Nat)(hi:i≤4*L):stationarySlotOld gr (ready.tapeB (Dp+Int.ofNat i))=stationarySlotOld gr (pack.cue.tapeB (Dp+Int.ofNat i))∧
      recordLeft (ready.tapeB (Dp+Int.ofNat i))=decide (i=0) := by
    rw [globalB,laneB]
    exact ⟨inv.stationRaw i hi,inv.stationLeft i hi⟩
  let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr)
  have lastB : out.tapeB=overwrite ready.tapeB ALo (F.put (ready.tapeB ALo) true) := mounted.2.2.2.2.1
  exact texActualFirstPostStationaryEndpointCustodyMaterial X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive
    parent pack.reset pack.cue ready out Dp ALo L _ separate resetHeld cueHeld (fun i hi=>(both i hi).1) (fun i hi=>(both i hi).2) lastB

end TwoTapes.Physical.Preparation
