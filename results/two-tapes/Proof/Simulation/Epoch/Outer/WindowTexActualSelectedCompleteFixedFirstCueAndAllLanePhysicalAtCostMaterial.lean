module
public import WindowTexActualSelectedCompleteFixedDecodedProgramChoiceMaterial
public import WindowTexActualSelectedCueOnlyCue79PhysicalFieldsProperMaterialAndNoZero
public import WindowTexActualSelectedCueOnlyAllLanePhysicalFieldsProperFromMeasuredCutMaterialAndNoZero
import Lean.Elab.Tactic.Omega
public import WindowTexActualSelectedFirstCuePacketCorrectedReadyDecisionLocalCostMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- One actual chosen measured first-decision tail on the once-chosen
finite alphabet and fixed full controller. Named S/P avoid expanding
the entire previous selected telescope. No new physical run assumed. -/
theorem texActualSelectedCompleteFixedFirstCueAndAllLanePhysicalAtCostMaterial {k g K:Nat}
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
    pack.reset.state=lift (texActualR6Cue79ReturnModeMaterial 0 W hk 0) →
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let Bc:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+10+2)*m)
    let cueN:=2*(2*m)+1
    let cueHigh:=Bp+Int.ofNat s+Int.ofNat (2*L)-Int.ofNat (2*m)+Int.ofNat (2*(2*m))
    let capPaid:=2+m+(m+m+2)
    let cueStage:=(if e=0 then 1 else e)+cueN+cueN
    let destPaid:=((2+((Bc-2-Bp).toNat+1)+s)+((4*L+1)+(4*L+1-2*L)))+(cueN+cueN)
    let cueHome:=cueN+((cueHigh-Bp).toNat+1)+s
    pack.cuePaid=capPaid+(1+(cueStage+(if e=0 then 0 else 1+e)+(destPaid+cueN+cueHome))) →
    let lanePaid:=texActualLaneClockMaterial cost (k-1+1)+((4*L+1)+(m+m)+(K*m+1))
    let zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let Aobs:=texActualRootSelectedDeepAReadMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    let Bobs:=texActualHeaderDigitObserveMaterial X.B.hd X.B.hr (texEpochRecordGuidePos X.C.hPositive)
    run S pack.reset pack.cuePaid=pack.cue ∧
    (∀t≤pack.cuePaid,(∀z,Aobs ((run S pack.reset t).tapeA z)=Aobs (pack.reset.tapeA z)) ∧
        (∀z,Bobs ((run S pack.reset t).tapeB z)=Bobs (pack.reset.tapeB z)) ∧ (run S pack.reset t).state≠returned) ∧
    (∀t<pack.cuePaid,(run S pack.reset t).state≠zero) ∧
    (∀t≤lanePaid,(∀z,Aobs ((run S pack.cue t).tapeA z)=Aobs (pack.cue.tapeA z)) ∧
        (∀z,Bobs ((run S pack.cue t).tapeB z)=Bobs (pack.cue.tapeB z)) ∧ (run S pack.cue t).state≠returned) ∧
    (∀t<lanePaid,(run S pack.cue t).state≠zero) :=by
  intro a b A BSize W pos close Q S P raw base U V read marked recordLeft lift returned cueMode readyMode _target start pack cost fields
    binding resetMode L e m Bc cueN cueHigh capPaid cueStage destPaid cueHome cueClock lanePaid zero Aobs Bobs
  let hs:0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)):=Nat.mul_pos (Nat.mul_pos X.B.hb (by decide)) (by decide)
  let old:Table 0 A BSize:=fun i=>Fin.elim0 i
  let baseRest:=texActualSelectedCompleteFixedCoreFallbackMaterial (texActualR6CoreExtraMaterial W) A BSize
  let T:=texActualSelectedCompleteFixedEpochBanksChoiceMaterial X
  let rootEntry:=texActualR6PreparedModeMaterial 0 W
  let restLater:=texActualSelectedEnlargedCompleteControllerRestMaterial hk X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB
    X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank (k+10) K (k*(315+2*k)+10) (texActualR6FirstDirectIngressModeCountMaterial k) baseRest
  let movingEntry:Fin W.movingCopy:=⟨0,by change 0<texOriginalActualMovingFullReturnCount K k+20; omega⟩
  have costReceipt:=fields.1
  have cue:=texActualSelectedCueOnlyCue79PhysicalFieldsProperMaterialAndNoZero (q:=0) (blocks:=k+10) (K:=K)
    X.C.hPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr
    hs X.B.hinner X.C.D X.C.E hk rfl Kroom s positive Bp logical ownsA ownsB writesA writesB
    old restLater movingEntry T rootEntry X.blank pack.reset pack.cue pack.cuePaid pack.reached.tapeB
    resetMode pack.cueState binding pack.inputCue cueClock
  have lanes:=texActualSelectedCueOnlyAllLanePhysicalFieldsProperFromMeasuredCutMaterialAndNoZero (q:=0) (blocks:=k+10) (K:=K)
    X.C.hPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr
    hs X.B.hinner X.C.D X.C.E hk rfl old restLater movingEntry T rootEntry X.blank pack.cue lanePaid
    pack.cueState costReceipt.2.1.first
  exact ⟨cue.1,cue.2.1,cue.2.2,lanes.1,lanes.2⟩

end TwoTapes.Physical.Preparation
