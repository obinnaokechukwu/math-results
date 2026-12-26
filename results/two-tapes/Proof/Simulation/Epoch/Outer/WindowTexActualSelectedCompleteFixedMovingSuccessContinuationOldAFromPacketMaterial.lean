module
public import WindowTexActualSelectedCompleteFixedMovingSuccessLocalOldAMaterial
public import WindowTexActualSelectedCompleteFixedMovingSuccessFromShiftPrimaryMaterial
public import WindowTexActualSelectedCompleteFixedMovingNextDecisionFromReachedMaterial
public import WindowTexActualMovingSuccessContinuationPacketCompactMaterial
public import WindowTexActualMovingSuccessNextBChartMaterial
public import WindowTexActualMovingSuccessCorridorCoordinatesMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual native success49 and next decision20 at the true
shift output. Exact physical raw fields belong to the same
paid local and global run. -/
theorem texActualSelectedCompleteFixedMovingSuccessContinuationOldAFromPacketMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (s j:Nat) (positive:0<s) (Kroom:8≤K) (more:j+1<2^texShortScale s) (A1 Bp:Int)
    (center:Fin k→Int) (reverse:Fin k→Bool) (used:Fin k→Nat)
    (vout:TexActualVirtualRecordMaterial k g)
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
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
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let _zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let _wrap (z:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) z (0:Fin 1) ordinal coin cursor latch
    let _Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let gr:=texEpochRecordGuidePos X.C.hPositive
    let _F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr)
    let _guide:=fun w:Fin BSize=>decide (texRefinedActualFullBpRead X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr w=1)
    let _loB:=fun w:Fin BSize=>rulerLowBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld gr w)))
    let _hiB:=fun w:Fin BSize=>rulerHighBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld gr w)))
    let nav:=texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    let _lane:Fin k:=⟨0,hk⟩
    let L:=2^s
    let m:=2^texShortExponent s
    let u:=texShortScale s
    let W0:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let Bc:=W0+Int.ofNat ((k+10+2)*m)
    let B0:=W0+Int.ofNat ((k+10+1)*m-1)
    let e:=texShortExponent s
    let ALo:=Bc-2-Int.ofNat (u-1)
    let _H:=W0+Int.ofNat (6*m)
    let saved:=W0+Int.ofNat (7*m+1)
    let Aj:=A1+Int.ofNat (j*(K*m))
    let AjNext:=A1+Int.ofNat ((j+1)*(K*m))
    ∀ (reference returned:Configuration Q A BSize),
    ∀ shift:TexActualMovingShiftedPhysicalPacketCompactMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E
      (lift (texActualR6MovingSuccessEntryMaterial 0 W rfl))
      Aj W0 Bc B0 ALo Bp m u e j K center reverse used vout returned,
    (∀ i<2^u,∀ t<K*m,rulerLowBit (unitRulerBits (nav (reference.tapeA (A1+Int.ofNat (i*(K*m)+t)))))=decide (t=0)) →
    (∀ z,rulerLowBit (unitRulerBits (nav (returned.tapeA z)))=rulerLowBit (unitRulerBits (nav (reference.tapeA z)))) →
    (∀ z,W0≤z → z≤Bc-2 → z≠saved → texEpochRecordLeftRead X.C.hPositive (returned.tapeB z)=decide (z=W0)) →
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*L) → ownsB z∧writesB z) →
    ∀ packet:TexActualMovingSuccessContinuationPacketCompactMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E
      (lift (if j+2=2^u then texActualR6MovingIncomingModeMaterial 0 W else texActualR6MovingSaverModeMaterial 0 W))
      Aj AjNext W0 Bc B0 ALo m u j K shift.out,
      TexActualMovingSuccessContinuationQuietCutMaterial S P source coins ordinal coin cursor latch (0:Fin 1) ownsA ownsB
        packet.successPaid packet.decisionPaid shift.out packet.ready packet.out →
      ∀z,(∀i≤4*m,z≠AjNext+Int.ofNat i) → stationarySlotOld (by decide:0<2) (packet.out.tapeA z)=stationarySlotOld (by decide:0<2) (shift.out.tapeA z) :=by
  intro a b A BSize W pos close Q S P lift zero wrap Work gr F guide loB hiB nav lane L m u W0 Bc B0 e ALo H saved Aj AjNext
    reference returned shift paintedLow returnLow _wholeLeft aRect bRect packet cut
  let BcNative:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+10+2)*m)
  let B0Native:=Bp+Int.ofNat s+Int.ofNat (4*L+1+((k+10+1)*m-1))
  let ALoNative:=BcNative-2-Int.ofNat (u-1)
  have bEq:BcNative=Bc:=by
    dsimp only [BcNative,Bc,W0]
    rw [show Int.ofNat (4*L+1+(k+10+2)*m)=Int.ofNat (4*L+1)+Int.ofNat ((k+10+2)*m) from (Int.ofNat_add_ofNat _ _).symm,←Int.add_assoc]
  have b0Eq:B0Native=B0:=by
    dsimp only [B0Native,B0,W0]
    rw [show Int.ofNat (4*L+1+((k+10+1)*m-1))=Int.ofNat (4*L+1)+Int.ofNat ((k+10+1)*m-1) from (Int.ofNat_add_ofNat _ _).symm,←Int.add_assoc]
  have aEq:ALoNative=ALo:=by dsimp only [ALoNative,ALo]; rw [bEq]
  have zeroNative:∀l:Fin k,∀z,H≤z→z≤BcNative-2→texEpochLaneGuideRead X.C.D X.C.hPositive (shift.out.tapeB z) l.castSucc=false:=by
    rw [bEq]; exact shift.zeroGuide
  have rightNative:∀z,H≤z→z≤BcNative-1→guide (shift.out.tapeB z)=decide (z=BcNative-1):=by
    rw [bEq]; exact shift.right
  have arithNative:∀i<u,let w:=shift.out.tapeB (ALoNative+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u):=by
    rw [aEq]; exact shift.arith
  have shortNative:∀i<m,let w:=shift.out.tapeB (B0Native+Int.ofNat i);loB w=decide (i=0)∧hiB w=decide (i+1=m):=by
    rw [b0Eq]; exact shift.shortB
  have countNative:texSlotCounterValue u (fun i=>F.digit (shift.out.tapeB (ALoNative+Int.ofNat i)))=j:=by
    rw [aEq]; exact shift.index
  have shiftedLow(z:Int):rulerLowBit (unitRulerBits (nav (shift.out.tapeA z)))=rulerLowBit (unitRulerBits (nav (reference.tapeA z))):=by
    exact (congrArg (fun w=>rulerLowBit (unitRulerBits w)) (shift.nav z)).trans (returnLow z)
  have old:=texActualSelectedCompleteFixedMovingSuccessLocalOldAMaterial X hk K s j positive Kroom more A1 Bp
    ownsA ownsB writesA writesB Q reference (phaseSpliceView (0:Fin 2) shift.out) rfl shift.poseA shift.poseB
    zeroNative shift.saved rightNative arithNative shortNative countNative paintedLow shiftedLow aRect bRect
  have mounted:=texActualSelectedCompleteFixedMovingSuccessFromShiftPrimaryMaterial X hk K source coins s j positive Kroom more A1 Bp ordinal coin cursor latch
    ownsA ownsB writesA writesB reference shift.out shift.state shift.poseA shift.poseB zeroNative shift.saved rightNative arithNative shortNative countNative
    paintedLow shiftedLow aRect bRect
  have bDate:Bp+Int.ofNat s+Int.ofNat (4*2^s+1+(k+10+2)*2^texShortExponent s)=Bc:=bEq
  dsimp only at old mounted
  rw [bDate] at old mounted
  have tape:=mounted.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro z off
  rw [packet.echoA,cut.readyEq,packet.successDate,tape]
  exact old z off

end TwoTapes.Physical.Preparation
