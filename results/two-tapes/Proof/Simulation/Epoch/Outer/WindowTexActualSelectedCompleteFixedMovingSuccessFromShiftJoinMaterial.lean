module
public import WindowTexActualSelectedCompleteFixedMovingSuccessFromShiftPrimaryMaterial
public import WindowTexActualSelectedCompleteFixedMovingSuccessFromShiftWindowFieldsMaterial
public import WindowTexActualSelectedCompleteFixedMovingSuccessFromShiftCounterFieldsMaterial
public import WindowTexActualSelectedCompleteFixedMovingSuccessMountMaterial
public import WindowTexActualMovingSuccessContinuationMeasuredMaterialFromLowChart
public import WindowTexActualMovingSuccessContinuationWindowFieldsMaterialFromLowChart
public import WindowTexActualMovingSuccessContinuationCounterCustodyFromLowChartMaterial
public import WindowTexActualConcreteMovingSuccessCounterFactorsMaterial
public import WindowTexActualEnlargedMovingReturnGrantsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual selected success49 from the measured successful-shift
inlet. The original attained low-chart reference is sufficient;
no second allocator or hypothetical next physical state. -/
theorem texActualSelectedCompleteFixedMovingSuccessFromShiftJoinMaterial {k g:Nat}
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
    let zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let wrap (z:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) z (0:Fin 1) ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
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
    let AjNext:=A1+Int.ofNat ((j+1)*(K*m))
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
    let out:=run S reached paid
    out.state=lift (texActualR6MovingCurrentDecisionModeMaterial 0 W) ∧
    (∀ t≤paid,Work t (wrap reached)=some (wrap (run S reached t),texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 t)) ∧
    (∀ t≤paid,ownsA (run S reached t).headA∧ownsB (run S reached t).headB) ∧
    (∀ t<paid,(run S reached t).state≠zero) ∧
    out.headA=AjNext ∧ out.headB=H ∧
    texSlotCounterValue u (fun i=>F.digit (out.tapeB (ALo+Int.ofNat i)))=j+1 ∧
    stationarySlotPayload (by decide:0<2) (out.tapeA Aj)=0 ∧ texEpochRecordLeftRead X.C.hPositive (out.tapeB saved)=false ∧
    (∀ z l,texEpochIncomingSlotDatum X.C.pPositive X.C.E (out.tapeA z) l=texEpochIncomingSlotDatum X.C.pPositive X.C.E (reached.tapeA z) l) ∧
    (∀ z,z≠Aj→(∀ i≤4*m,z≠AjNext+Int.ofNat i)→ out.tapeA z=reached.tapeA z) ∧
    (∀ i<m,let w:=out.tapeA (AjNext+Int.ofNat i);rulerLowBit (texActualDetectorFixedShortRead X.C.pPositive X.A.ha X.A.hA w)=decide (i=0)∧
      rulerHighBit (texActualDetectorFixedShortRead X.C.pPositive X.A.ha X.A.hA w)=decide (i+1=m)) ∧
    (∀ i≤4*m,texEpochSlotOneWindowCap (out.tapeA (AjNext+Int.ofNat i))=decide (i=4*m)) ∧
    (∀ z,H≤z→ z≤Bc-2→ texEpochLaneGuideRead X.C.D X.C.hPositive (out.tapeB z) lane.castSucc=false) ∧
    (∀ z,z≠H→ z≠saved→(∀ i<u,z≠ALo+Int.ofNat i)→ out.tapeB z=reached.tapeB z) ∧
    paid≤(2*(k+10)+K+28)*m ∧
    (∀ v,v<ALo→ stationarySlotOld gr (out.tapeB v)=stationarySlotOld gr (reached.tapeB v)) ∧
    (∀ v,v<ALo→∀ l,l≠lane.castSucc→ texEpochLaneGuideRead X.C.D X.C.hPositive (out.tapeB v) l=texEpochLaneGuideRead X.C.D X.C.hPositive (reached.tapeB v) l) ∧
    (∀ v,v<ALo→ v≠saved→ texEpochRecordLeftRead X.C.hPositive (out.tapeB v)=texEpochRecordLeftRead X.C.hPositive (reached.tapeB v)) ∧
    (∀ z,nav (out.tapeA z)=nav (reached.tapeA z)) ∧
    (∀ v,v≠H→ v≠saved→ F.oldWord (out.tapeB v)=F.oldWord (reached.tapeB v)) ∧
    (∀ i<u,let w:=out.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) ∧
    (∀ i<m,let w:=out.tapeB (B0+Int.ofNat i);loB w=decide (i=0)∧hiB w=decide (i+1=m)) :=by
  intro a b A BSize W pos close Q S P lift zero wrap Work gr F guide loB hiB nav lane L m u W0 Bc B0 ALo H saved Aj AjNext reference reached mode atA atB
    zeroGuide savedLeft rightChart arithChart shortChart index paintedLow guideHeld aRect bRect fPaid aPaid rPaid paid out
  have primary:=texActualSelectedCompleteFixedMovingSuccessFromShiftPrimaryMaterial X hk K source coins s j positive Kroom more A1 Bp ordinal coin cursor latch ownsA ownsB writesA writesB
    reference reached mode atA atB zeroGuide savedLeft rightChart arithChart shortChart index paintedLow guideHeld aRect bRect
  have raw:=texActualSelectedCompleteFixedMovingSuccessFromShiftWindowFieldsMaterial X hk K source coins s j positive Kroom more A1 Bp ordinal coin cursor latch ownsA ownsB writesA writesB
    reference reached mode atA atB zeroGuide savedLeft rightChart arithChart shortChart index paintedLow guideHeld aRect bRect
  have counters:=texActualSelectedCompleteFixedMovingSuccessFromShiftCounterFieldsMaterial X hk K source coins s j positive Kroom more A1 Bp ordinal coin cursor latch ownsA ownsB writesA writesB
    reference reached mode atA atB zeroGuide savedLeft rightChart arithChart shortChart index paintedLow guideHeld aRect bRect
  obtain ⟨state,work,visits,proper,poseA,poseB,count,retired,cleared,datum,off,short,cap,zeroOut,exterior,bill,tapeA,tapeB⟩:=primary
  refine ⟨state,work,visits,proper,poseA,poseB,count,retired,cleared,datum,off,short,cap,zeroOut,exterior,bill,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [tapeB]; exact raw.1
  · rw [tapeB]; exact raw.2.1
  · rw [tapeB]; exact raw.2.2.1
  · rw [tapeA]; exact raw.2.2.2
  · rw [tapeB]; exact counters.1
  · rw [tapeB]; exact counters.2.1
  · rw [tapeB]; exact counters.2.2

end TwoTapes.Physical.Preparation
