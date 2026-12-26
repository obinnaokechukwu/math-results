module
public import WindowTexActualSelectedCompleteFixedFirstCausalAtCostMaterial
public import WindowTexActualFirstReturnCue79PaidCapMaterial
public import WindowTexActualFirstCausalDatumMeasuredTariffMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual chosen first causal datum cost at the very same measured cue and lane-cost packet. The first native causal theorem gives the two exact datum clock equalities, and the native local all-lane/corrected-ready/decision receipt supplies their actual scalar bounds. No new run or other child is chosen. -/
theorem texActualSelectedCompleteFixedFirstCausalDatumTariffMaterial {k g K:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (s epochStart row price startupConstant:Nat) (positive:0<s) (Kroom:8≤K) (A1 Bp:Int)
    (logical:TexActualVirtualRecordMaterial k g) (ordinal cursor:Nat)
    (ownsA ownsB writesA writesB:Int→ Prop):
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
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let scale:=texShortScale s
    let Dp:=Bp+Int.ofNat s
    let Bc:=Dp+Int.ofNat (4*L+1+(k+10+2)*m)
    let _B0:=Dp+Int.ofNat (4*L+1+((k+10+1)*m-1))
    let center:=fun _ : Fin k=>2*L
    let stageLen:=((Bc-2)-Bp).toNat+1
    let stageCut:=(1+(4*m+2))+((4*m+1)+((Bc-2-Bp).toNat+1+s))
    let n:=4*m+1
    let bill:=fun j : Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let stagePaid:=stageLen+(stageCut+(List.ofFn bill).sum)
    let aTime:=((Bc-1)-Dp).toNat+1+1
    let pTime:=(s+1)+(e+(e+e))+s
    let branchPaid:=if e=0 then aTime+11+2 else pTime+aTime+(e+(e+e)+2+e)+(n+(n+n+(e+e)))
    let ingressPaid:=stagePaid+1+branchPaid
    pack.ingressPaid=ingressPaid →
    let cueN:=2*(2*m)+1
    let cueHigh:=Dp+Int.ofNat (2*L)-Int.ofNat (2*m)+Int.ofNat (2*(2*m))
    let capPaid:=2+m+(m+m+2)
    let cueStage:=(if e=0 then 1 else e)+cueN+cueN
    let destPaid:=((2+((Bc-2-Bp).toNat+1)+s)+((4*L+1)+(4*L+1-2*L)))+(cueN+cueN)
    let cueHome:=cueN+((cueHigh-Bp).toNat+1)+s
    pack.cuePaid=capPaid+(1+(cueStage+(if e=0 then 0 else 1+e)+(destPaid+cueN+cueHome))) →
    let resetClock:=2+K*m+(K*m+(m-(if K%2=0 then m-1 else 0))+2)
    pack.resetPaid=resetClock →
    let lanePaid:=texActualLaneClockMaterial cost (k-1+1)+((4*L+1)+(m+m)+(K*m+1))
    let H:=Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m)
    let ALo:=Bc-2-Int.ofNat (scale-1)
    let pPaid:=(5*m+1)+1+((Bc-1)-H).toNat+1+1
    let rPaid:=((Bc-2)-H).toNat+1+1
    let readyPaid:=pPaid+3*m+(4*m+2+4*m+1)+rPaid
    let dWait:=((Bc-1)-H).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+scale
    let decisionPaid:=1+dWait+rPaid
    let tailPaid:=readyPaid+decisionPaid
    let measuredStartup:=4*(k+10)+2*K+115
    let _laneCoeff:=7*K+2*(k+10)+2*k+114
    let firstTariff:=7*K+8*(k+10)+166+48*k+k*(7*K+190+2*(k+10+2)+2*k)
    measuredStartup≤startupConstant →
    pack.startupPaid≤measuredStartup*L →
    ∀ d:TexActualCausalFrameSlotDatumMaterial
      (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) (Fin k→Fin g),
    d.prePaid=pack.startupPaid+pack.ingressPaid →
    d.postPaid=pack.resetPaid+pack.cuePaid+lanePaid+tailPaid →
    d.prePaid+2+d.postPaid≤(startupConstant+firstTariff)*L := by
  intro a b A BSize W pos close Q S P raw base U V recordRead marked recordLeft lift returned cueMode readyMode start pack cost costFields
    L e m scale Dp Bc _B0 center stageLen stageCut n bill stagePaid aTime pTime branchPaid ingressPaid ingressDate
    cueN cueHigh capPaid cueStage destPaid cueHome cueClock resetClock resetDate lanePaid H ALo pPaid rPaid readyPaid dWait decisionPaid tailPaid
    measuredStartup laneCoeff firstTariff startupRoom startupCap datum preDate postDate
  have laneCap : lanePaid≤(k*laneCoeff+K+6)*L:=costFields.1.2.2.1
  have readyFields:=costFields.2.2.2.2.2.2.2.2
  obtain ⟨_bank,_stop,_headA,_headB,_counter,_short,_cap,_nav,_data,_outside,readyCap,_arith,_index,decisionFields⟩:=readyFields
  obtain ⟨_none,_state,_dA,_dB,_tapeA,_tapeB,_visits,_live,decisionCap⟩:=decisionFields
  have readyBound : readyPaid≤(2*(k+10)+16)*m:=readyCap
  have decisionBound : decisionPaid≤(2*(k+10)+3)*m:=decisionCap
  have eStrict:e<s:=by
    change texShortExponent s<s
    rw [(texActualPhysicalShortScaleMatchesScheduleMaterial s).2.1]
    exact (texActualStrictChildScaleAndDateMaterial s row 0 epochStart positive).1
  have mp:0<m:=Nat.two_pow_pos _
  have mL:m≤L:=Nat.pow_le_pow_right (by decide:0<2) eStrict.le
  have eM:e≤m:=Nat.le_of_lt Nat.lt_two_pow_self
  have sL:s≤L:=unaryCountSizeBound s
  have resetCap:resetClock≤(2*K+5)*m:=by
    dsimp [resetClock]
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  have layout:Bc=Bp+Int.ofNat s+Int.ofNat (4*L+1)+Int.ofNat ((k+10+2)*m) := by
    have splitCast : Int.ofNat (4*L+1+(k+10+2)*m)=Int.ofNat (4*L+1)+Int.ofNat ((k+10+2)*m):=Int.natCast_add _ _
    change Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+10+2)*m)=_
    exact (congrArg (fun x:Int=>Bp+Int.ofNat s+x) splitCast).trans (Int.add_assoc _ _ _).symm
  have cueBound:capPaid+(1+(cueStage+(if e=0 then 0 else 1+e)+(destPaid+cueN+cueHome)))≤(k+10+70)*L:=
    texActualFirstReturnCue79PaidCapMaterial (k+10) s e m L mp mL eM sL Bp Bc layout
  have cueCap:pack.cuePaid≤(k+10+70)*L:=by rw [cueClock]; exact cueBound
  have preExact:datum.prePaid=pack.startupPaid+ingressPaid:=preDate.trans (congrArg (fun t=>pack.startupPaid+t) ingressDate)
  have postExact:datum.postPaid=resetClock+pack.cuePaid+lanePaid+(readyPaid+decisionPaid):=by
    rw [postDate,resetDate]
  exact texActualFirstCausalDatumMeasuredTariffMaterial k (k+10) K s pack.startupPaid pack.cuePaid lanePaid readyPaid decisionPaid startupConstant
    positive Kroom Bp datum startupRoom startupCap resetCap cueCap laneCap readyBound decisionBound preExact postExact

end TwoTapes.Physical.Preparation
