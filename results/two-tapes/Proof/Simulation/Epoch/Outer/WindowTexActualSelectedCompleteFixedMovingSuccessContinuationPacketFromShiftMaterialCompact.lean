module
public import WindowTexActualSelectedCompleteFixedMovingSuccessMountMaterial
public import WindowTexActualSelectedCompleteFixedMovingSuccessLocalPrimaryMaterial
public import WindowTexActualConcreteMovingSuccessCounterFactorsMaterial
public import WindowTexActualEnlargedMovingReturnGrantsMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualMovingSuccessContinuationObserverRowsMaterial
public import WindowTexActualSelectedFirstReadyDecisionOriginalFieldsRunMaterial
public import WindowTexActualSelectedCompleteFixedMovingPostPieceProperMaterial
public import WindowTexActualSelectedCompleteFixedMovingSuccessFromShiftJoinMaterial
public import WindowTexActualSelectedCompleteFixedMovingNextDecisionFromReachedMaterial
public import WindowTexActualMovingSuccessContinuationPacketCompactMaterial
public import WindowTexActualMovingSuccessNextBChartMaterial
public import WindowTexActualMovingSuccessCorridorCoordinatesMaterial
public import WindowTexActualMovingSuccess49PhysicalPacketMaterial
public import WindowTexActualMovingObservedQuietPrefixMaterial
public import WindowTexActualSelectedCompleteFixedMovingDecisionAfterSuccess49PacketMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual selected success49 from the measured successful-shift
inlet. The original attained low-chart reference is sufficient;
no second allocator or hypothetical next physical state. -/
theorem texActualSelectedCompleteFixedMovingSuccessFromShiftObserversMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (s j:Nat) (positive:0<s) (Kroom:8≤K) (more:j+1<2^texShortScale s) (A1 Bp:Int)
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
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr)
    let guide:=fun w:Fin BSize=>decide (texRefinedActualFullBpRead X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr w=1)
    let loB:=fun w:Fin BSize=>rulerLowBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld gr w)))
    let hiB:=fun w:Fin BSize=>rulerHighBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld gr w)))
    let nav:=texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    let lane:Fin k:=⟨0,hk⟩
    let L:=2^s
    let m:=2^texShortExponent s
    let u:=texShortScale s
    let W0:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let Bc:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+10+2)*m)
    let B0:=Bp+Int.ofNat s+Int.ofNat (4*L+1+((k+10+1)*m-1))
    let ALo:=Bc-2-Int.ofNat (u-1)
    let H:=W0+Int.ofNat (6*m)
    let saved:=W0+Int.ofNat (7*m+1)
    let Aj:=A1+Int.ofNat (j*(K*m))
    let _AjNext:=A1+Int.ofNat ((j+1)*(K*m))
    ∀ (reference reached:Configuration Q A BSize),
    reached.state=lift (texActualR6MovingSuccessEntryMaterial 0 W rfl) →
    reached.headA=Aj → reached.headB=H →
    (∀ l:Fin k,∀z,H≤z→ z≤Bc-2→ texEpochLaneGuideRead X.C.D X.C.hPositive (reached.tapeB z) l.castSucc=false) →
    (∀ i≤m+1,texEpochRecordLeftRead X.C.hPositive (reached.tapeB (H+Int.ofNat i))=decide (i=m+1)) →
    (∀ z,H≤z→ z≤Bc-1→ guide (reached.tapeB z)=decide (z=Bc-1)) →
    (∀ i<u,let w:=reached.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) →
    (∀ i<m,let w:=reached.tapeB (B0+Int.ofNat i);loB w=decide (i=0)∧hiB w=decide (i+1=m)) →
    texSlotCounterValue u (fun i=>F.digit (reached.tapeB (ALo+Int.ofNat i)))=j →
    (∀ i<2^u,∀ t<K*m,rulerLowBit (unitRulerBits (nav (reference.tapeA (A1+Int.ofNat (i*(K*m)+t)))))=decide (t=0)) →
    (∀ z,rulerLowBit (unitRulerBits (nav (reached.tapeA z)))=rulerLowBit (unitRulerBits (nav (reference.tapeA z)))) →
    (∀ z,A1≤z→ z<A1+Int.ofNat (K*L)→ ownsA z∧writesA z) →
    (∀ z,Bp≤z→ z<Bp+Int.ofNat ((k+10+15)*L)→ ownsB z∧writesB z) →
    let fPaid:=m+4
    let aPaid:=((Bc-1)-saved).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u+(1+K*m)
    let rPaid:=(u+(m+(m+m))+u)+u+(4*m+2+4*m+1)+(((Bc-2)-H).toNat+1+1)
    let paid:=1+fPaid+aPaid+rPaid
    let localBase:=phaseSpliceView (0:Fin 2) reached
    let localSeed:=phaseSpliceOldCfg 26 (phaseSpliceOldCfg 15 (phaseSpliceOldCfg 6 localBase))
    let localTable:=texActualMovingSuccessContinuationTableMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive F loB hiB guide X.C.D X.C.hPositive lane
    let _localEnd:=run localTable localSeed paid
    let _out:=run S reached paid
    let Aobs:=texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    let Bobs:=texActualHeaderDigitObserveMaterial X.B.hd X.B.hr gr
    let returned:=lift (texActualR6ReturnedModeMaterial 0 W)
    ∀ t≤paid,(∀ z,Aobs ((run S reached t).tapeA z)=Aobs (reached.tapeA z)) ∧
      (∀ z,Bobs ((run S reached t).tapeB z)=Bobs (reached.tapeB z)) ∧ (run S reached t).state≠returned :=by
  intro a b A BSize W pos close Q S P lift zero wrap Work gr F guide loB hiB nav lane L m u W0 Bc B0 ALo H saved Aj AjNext reference reached mode atA atB
    zeroGuide savedLeft rightChart arithChart shortChart index paintedLow guideHeld aRect bRect fPaid aPaid rPaid paid localBase localSeed localTable localEnd out Aobs Bobs returned
  have localMeasured:=texActualSelectedCompleteFixedMovingSuccessLocalPrimaryMaterial X hk K s j positive Kroom more A1 Bp
    ownsA ownsB writesA writesB Q reference localBase rfl atA atB zeroGuide savedLeft rightChart arithChart shortChart index paintedLow guideHeld aRect bRect
  obtain ⟨measured,hit,_⟩:=localMeasured
  have mount:=texActualSelectedCompleteFixedMovingSuccessMountMaterial X hk K source coins 0 ordinal coin cursor latch ownsA ownsB reached paid mode
    (fun t ht eq=>measured.first t ht (eq.trans hit.symm)) hit measured.visits
  let post:=texActualR6ConcreteMovingPostBanksMaterial hk X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E
  let bank:=texActualR6PostBankDescriptorMaterial (q:=0) W rfl post (0:Fin 9)
  let output:=fun i=>lift (texActualR6MovingPostSubRetagMaterial 0 W bank.off bank.room bank.exit i)
  have replay:∀t≤paid,run S reached t=texActualMovingRetagCfgMaterial output (run bank.bank localSeed t):=mount.1
  have oldFactor:∀ x y:Fin BSize,F.oldWord x=F.oldWord y → Bobs x=Bobs y:=by
    intro x y eq
    have held:=texActualSelectedCounterOldWordParentFieldsMaterial (a:=a) X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive x y eq
    exact Prod.ext held.1 held.2.1
  have rows:TexActualSelectedPhysicalObserverRowsMaterial bank.bank Aobs Bobs:=
    texActualMovingSuccessContinuationObserverRowsMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive loB hiB guide F X.C.D X.C.hPositive lane
      Aobs Bobs (fun _ _ eq=>eq) (texActualHeaderDigitRawFactorMaterial X.B.hd X.B.hr gr) oldFactor
  have localFields:=texActualLateProjectedRowRunCustodyMaterial bank.bank Aobs Bobs rows localSeed
  intro t ht
  have exactRun:=replay t ht
  have fields:=localFields t
  refine ⟨?_,?_,?_⟩
  · intro z
    rw [exactRun]
    exact fields.1 z
  · intro z
    rw [exactRun]
    exact fields.2 z
  · by_cases early:t<paid
    · have noExit:bank.exit (run bank.bank localSeed t).state=none:=
        (texActualR6MovingPostExitNoneMaterial (q:=0) W rfl post (0:Fin 9) _).2
          (fun eq=>measured.first t early ((Fin.ext eq).trans hit.symm))
      rw [exactRun]
      change lift (texActualR6MovingPostSubRetagMaterial 0 W bank.off bank.room bank.exit (run bank.bank localSeed t).state)≠returned
      intro eq
      exact texActualMovingPostPieceProperRetagMaterial 0 W bank.off bank.room bank.exit _ noExit
        ((texActualEpochSentinelOldModeInjectiveMaterial (q:=0+texActualR6CoreExtraMaterial W) pos.count close.count) eq)
    · have same:t=paid:=Nat.le_antisymm ht (Nat.le_of_not_gt early)
      rw [same,mount.2.1]
      intro eq
      exact (texActualR6CorePhysicalBankOutsideDispatchMaterial 0 W 9 (by decide)
        (⟨28,by change 28<(28+20)+14*(W.lanes-1+1); omega⟩:Fin (texActualR6CoreRangeWidthMaterial W 9))).2.1
        ((texActualEpochSentinelOldModeInjectiveMaterial (q:=0+texActualR6CoreExtraMaterial W) pos.count close.count) eq)

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual native success49 and next decision20 at the true
shift output. Exact physical raw fields belong to the same
paid local and global run. -/
theorem texActualSelectedCompleteFixedMovingSuccess49PacketFromShiftMaterial {k g:Nat}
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
    let wrap (z:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) z (0:Fin 1) ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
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
    let Aobs:=fun w=>consumedPackedKeepB X.A.ha0 (texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive w)
    let Bobs:=texActualHeaderDigitObserveMaterial X.B.hd X.B.hr gr
    let parentReturned:=lift (texActualR6ReturnedModeMaterial 0 W)
    ∃ packet:TexActualMovingSuccess49PhysicalPacketMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E
      (lift (texActualR6MovingCurrentDecisionModeMaterial 0 W))
      Aj AjNext W0 Bc B0 ALo m u j K shift.out,
    packet.out=run S shift.out packet.successPaid ∧
    (∀t≤packet.successPaid,Work t (wrap shift.out)=some (wrap (run S shift.out t),texTwoTapeOriginalQuietReports (run S shift.out) cursor ordinal 0 t)) ∧
    TexActualMovingObservedQuietPrefixMaterial S ownsA ownsB Aobs Bobs parentReturned Bp s shift.out packet.successPaid :=by
  intro a b A BSize W pos close Q S P lift zero wrap Work gr F guide loB hiB nav lane L m u W0 Bc B0 e ALo H saved Aj AjNext
    reference returned shift paintedLow returnLow wholeLeft aRect bRect Aobs Bobs parentReturned
  have live:j<2^u:=Nat.lt_of_succ_lt more
  have grants:=texActualEnlargedMovingReturnGrantsMaterial s k K j positive Kroom live A1 Bp ownsA ownsB writesA writesB aRect bRect
  have addr:=texActualMovingSuccessCorridorCoordinatesMaterial k m u W0 grants.1 grants.2.2.1 grants.2.2.2.1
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
  let fPaid:=m+4
  let aPaid:=((BcNative-1)-saved).toNat+1+(1+((BcNative-1)-1-ALoNative).toNat+1)+2*u+(1+K*m)
  let rPaid:=(u+(m+(m+m))+u)+u+(4*m+2+4*m+1)+(((BcNative-2)-H).toNat+1+1)
  let successPaid:=1+fPaid+aPaid+rPaid
  let ready:=run S shift.out successPaid
  have success:=texActualSelectedCompleteFixedMovingSuccessFromShiftJoinMaterial X hk K source coins s j positive Kroom more A1 Bp ordinal coin cursor latch
    ownsA ownsB writesA writesB reference shift.out shift.state shift.poseA shift.poseB zeroNative shift.saved rightNative arithNative shortNative countNative
    paintedLow shiftedLow aRect bRect
  obtain ⟨readyMode,successWork,successVisits,_proper,readyA,readyB,newCount,flag,cleared,datum,off,short,cap,zeroOut,exterior,successBill,rawB,otherB,leftB,navHeld,oldWord,newArith,newShort⟩:=success
  have rawBCanonical:∀z,z<ALo → stationarySlotOld gr (ready.tapeB z)=stationarySlotOld gr (shift.out.tapeB z):=fun z lo=>rawB z (by change z<ALoNative; rw [aEq]; exact lo)
  have otherBCanonical:∀z,z<ALo → ∀l,l≠lane.castSucc → texEpochLaneGuideRead X.C.D X.C.hPositive (ready.tapeB z) l=texEpochLaneGuideRead X.C.D X.C.hPositive (shift.out.tapeB z) l:=by
    intro z lo l ne
    exact otherB z (by change z<ALoNative; rw [aEq]; exact lo) l ne
  have leftBCanonical:∀z,z<ALo → z≠saved → texEpochRecordLeftRead X.C.hPositive (ready.tapeB z)=texEpochRecordLeftRead X.C.hPositive (shift.out.tapeB z):=by
    intro z lo ne
    exact leftB z (by change z<ALoNative; rw [aEq]; exact lo) ne
  have exteriorCanonical:∀z,z≠H → z≠saved → (∀i<u,z≠ALo+Int.ofNat i) → ready.tapeB z=shift.out.tapeB z:=by
    intro z h sv off
    exact exterior z h sv (fun i hi=>by change z≠ALoNative+Int.ofNat i; rw [aEq]; exact off i hi)
  have zeroCanonical:∀z,H≤z → z≤Bc-2 → texEpochLaneGuideRead X.C.D X.C.hPositive (ready.tapeB z) lane.castSucc=false:=fun z lo hi=>zeroOut z lo (by change z≤BcNative-2; rw [bEq]; exact hi)
  have countCanonical:texSlotCounterValue u (fun i=>F.digit (ready.tapeB (ALo+Int.ofNat i)))=j+1:=by have h:=newCount; change texSlotCounterValue u (fun i=>F.digit (ready.tapeB (ALoNative+Int.ofNat i)))=j+1 at h; rw [aEq] at h; exact h
  have arithCanonical:∀i<u,let w:=ready.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u):=by intro i hi; have h:=newArith i hi; change F.lo (ready.tapeB (ALoNative+Int.ofNat i))=decide (i=0)∧F.hi (ready.tapeB (ALoNative+Int.ofNat i))=decide (i+1=u) at h; rw [aEq] at h; exact h
  have shortCanonical:∀i<m,let w:=ready.tapeB (B0+Int.ofNat i);loB w=decide (i=0)∧hiB w=decide (i+1=m):=by intro i hi; have h:=newShort i hi; change loB (ready.tapeB (B0Native+Int.ofNat i))=decide (i=0)∧hiB (ready.tapeB (B0Native+Int.ofNat i))=decide (i+1=m) at h; rw [b0Eq] at h; exact h
  have shiftLeft(z:Int)(lo:W0≤z)(hi:z≤Bc-2)(ne:z≠saved):
      texEpochRecordLeftRead X.C.hPositive (shift.out.tapeB z)=decide (z=W0):=
    (shift.left z).trans (wholeLeft z lo hi ne)
  have beforeRight(z:Int)(lo:W0≤z)(hi:z≤Bc-1):guide (shift.out.tapeB z)=decide (z=Bc-1):=by
    by_cases right:H≤z
    · exact shift.right z right hi
    · have bound:z≤Bc-2:=by
        have h:H≤W0+Int.ofNat (8*m):=Int.add_le_add_left (Int.ofNat_le.mpr (by omega)) _
        have r:=addr.2.2.2.2.2.1
        omega
      have bpLt:Bp<W0:=by
        dsimp only [W0]
        have nn:0≤Int.ofNat s:=Int.ofNat_le.mpr (Nat.zero_le _)
        have pp:0<Int.ofNat (4*L+1):=Int.ofNat_lt.mpr (Nat.succ_pos _)
        omega
      exact (shift.rawHome z (bpLt.le.trans lo) bound).trans
        ((decide_eq_false (by omega:z≠Bp)).trans (decide_eq_false (by omega:z≠Bc-1)).symm)
  have highArith:ALo+Int.ofNat (u-1)=Bc-2:=by
    dsimp only [ALo]; omega
  have Bfacts:=texActualMovingSuccessNextBChartMaterial X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E lane
    W0 Bp Bc ALo m u shift.out.tapeB ready.tapeB grants.1 grants.2.2.1 addr.2.2.2.1 addr.2.2.2.2.1
    highArith rawBCanonical otherBCanonical leftBCanonical oldWord exteriorCanonical cleared zeroCanonical shift.zeroGuide shiftLeft shift.wall beforeRight shift.rawHome
  obtain ⟨guideHeld,allLeft,wall,allZero,signs,bOff,windowRaw⟩:=Bfacts
  have actualObs:=texActualSelectedCompleteFixedMovingSuccessFromShiftObserversMaterial X hk K source coins s j positive Kroom more A1 Bp ordinal coin cursor latch
    ownsA ownsB writesA writesB reference shift.out shift.state shift.poseA shift.poseB zeroNative shift.saved rightNative arithNative shortNative countNative
    paintedLow shiftedLow aRect bRect
  let packet:TexActualMovingSuccess49PhysicalPacketMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
    X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E
    (lift (texActualR6MovingCurrentDecisionModeMaterial 0 W)) Aj AjNext W0 Bc B0 ALo m u j K shift.out:={
    successPaid:=successPaid,out:=ready
    successDate:=by dsimp only [successPaid,fPaid,aPaid,rPaid]; rw [bEq,aEq]
    state:=readyMode,poseA:=readyA,poseB:=readyB,successCap:=successBill,
    capRetired:=flag,datum:=datum,aOff:=off,short:=short,cap:=cap,nav:=navHeld,count:=countCanonical,arith:=arithCanonical,
    shortB:=shortCanonical,guide:=guideHeld,left:=allLeft,wall:=wall,zero:=allZero,signs:=signs,bOff:=bOff,windowRaw:=windowRaw
  }
  have obs:TexActualMovingObservedQuietPrefixMaterial S ownsA ownsB Aobs Bobs parentReturned Bp s shift.out successPaid:=
    ⟨successVisits,fun t ht z=>congrArg (consumedPackedKeepB X.A.ha0) ((actualObs t ht).1 z),
      fun t ht i _=>(actualObs t ht).2.1 (Bp+Int.ofNat i),fun t ht=>(actualObs t ht).2.2⟩
  exact ⟨packet,rfl,successWork,obs⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual native success49 and next decision20 at the true
shift output. Exact physical raw fields belong to the same
paid local and global run. -/
theorem texActualSelectedCompleteFixedMovingSuccessContinuationPacketFromShiftMaterialCompact {k g:Nat}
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
    let Aobs:=fun w=>consumedPackedKeepB X.A.ha0 (texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive w)
    let Bobs:=texActualHeaderDigitObserveMaterial X.B.hd X.B.hr gr
    let parentReturned:=lift (texActualR6ReturnedModeMaterial 0 W)
    ∃ packet:TexActualMovingSuccessContinuationPacketCompactMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E
      (lift (if j+2=2^u then texActualR6MovingIncomingModeMaterial 0 W else texActualR6MovingSaverModeMaterial 0 W))
      Aj AjNext W0 Bc B0 ALo m u j K shift.out,
      TexActualMovingSuccessContinuationQuietCutMaterial S P source coins ordinal coin cursor latch (0:Fin 1) ownsA ownsB
        packet.successPaid packet.decisionPaid shift.out packet.ready packet.out ∧
      TexActualMovingObservedQuietPrefixMaterial S ownsA ownsB Aobs Bobs parentReturned Bp s shift.out packet.successPaid ∧
      TexActualMovingObservedQuietPrefixMaterial S ownsA ownsB Aobs Bobs parentReturned Bp s packet.ready packet.decisionPaid :=by
  intro a b A BSize W pos close Q S P lift zero wrap Work gr F guide loB hiB nav lane L m u W0 Bc B0 e ALo H saved Aj AjNext
    reference returned shift paintedLow returnLow wholeLeft aRect bRect Aobs Bobs parentReturned
  have measured:=texActualSelectedCompleteFixedMovingSuccess49PacketFromShiftMaterial X hk K source coins s j positive Kroom more A1 Bp
    center reverse used vout ordinal coin cursor latch ownsA ownsB writesA writesB reference returned shift paintedLow returnLow wholeLeft aRect bRect
  obtain ⟨ready,readyEq,successWork,successObs⟩:=measured
  exact texActualSelectedCompleteFixedMovingDecisionAfterSuccess49PacketMaterial X hk K source coins s j positive Kroom more A1 Bp
    center reverse used vout ordinal coin cursor latch ownsA ownsB writesA writesB returned shift ready readyEq successWork successObs aRect bRect

end TwoTapes.Physical.Preparation
