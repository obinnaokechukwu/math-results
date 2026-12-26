module
public import WindowTexActualSelectedAnyMovingDecisionAtReachedMaterial
public import WindowTexActualSelectedEnlargedCompleteCoreCurrentDecisionWorkMaterial
public import WindowTexActualSelectedCompleteFixedDecodedProgramChoiceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual now-reached next-decision mode after success49,
from its real index/ruler/guide fields. Pays the actual decision20
once, returns a live saver or actual last incoming mode, retaining
both measured tapes. -/
theorem texActualSelectedCompleteFixedMovingNextDecisionFromReachedMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (s j:Nat) (positive:0<s) (Kroom:8≤K) (live:j<2^texShortScale s) (A1 Bp:Int)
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
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr)
    let guide:=fun w:Fin BSize=>decide (texRefinedActualFullBpRead X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr w=1)
    let L:=2^s
    let m:=2^texShortExponent s
    let u:=texShortScale s
    let W0:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let Bc:=W0+Int.ofNat ((k+10+2)*m)
    let ALo:=Bc-2-Int.ofNat (u-1)
    let H:=W0+Int.ofNat (6*m)
    let Aj:=A1+Int.ofNat (j*(K*m))
    ∀ reached:Configuration Q A BSize,
    reached.state=lift (texActualR6MovingCurrentDecisionModeMaterial 0 W) → reached.headA=Aj → reached.headB=H →
    (∀ z,H≤z → z≤Bc-1 → guide (reached.tapeB z)=decide (z=Bc-1)) →
    (∀ l:Fin k,∀ z,H≤z → z≤Bc-2 → texEpochLaneGuideRead X.C.D X.C.hPositive (reached.tapeB z) l.castSucc=false) →
    (∀ i<u,let w:=reached.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) →
    texSlotCounterValue u (fun i=>F.digit (reached.tapeB (ALo+Int.ofNat i)))=j →
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*L) → ownsB z∧writesB z) →
    let d:=((Bc-1)-H).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+u
    let scan:=((Bc-2)-H).toNat+1+1
    let paid:=1+d+scan
    let out:=run S reached paid
    out.state=lift (if j+1=2^u then texActualR6MovingIncomingModeMaterial 0 W else texActualR6MovingSaverModeMaterial 0 W) ∧
    out.headA=Aj ∧ out.headB=H ∧ out.tapeA=reached.tapeA ∧ out.tapeB=reached.tapeB ∧
    (∀ t≤paid,Work t (wrap reached)=some (wrap (run S reached t),texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 t)) ∧
    (∀ t≤paid,ownsA (run S reached t).headA∧ownsB (run S reached t).headB) ∧ paid≤(2*(k+10)+3)*m :=by
  intro a b A BSize W pos close Q S P lift zero wrap Work gr F guide L m u W0 Bc ALo H Aj reached mode atA atB right zeroGuide arith index aRect bRect
    d scan paid out
  let old:Table 0 A BSize:=fun i=>Fin.elim0 i
  let fallback:=texActualSelectedCompleteFixedCoreFallbackMaterial (texActualR6CoreExtraMaterial W) A BSize
  let T:=texActualSelectedCompleteFixedEpochBanksChoiceMaterial X
  let rootEntry:=texActualR6PreparedModeMaterial 0 W
  let hs:0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)):=Nat.mul_pos (Nat.mul_pos X.B.hb (by decide)) (by decide)
  let BcNative:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+10+2)*m)
  let ANative:=BcNative-2-Int.ofNat (u-1)
  have grants:=texActualEnlargedMovingReturnGrantsMaterial s k K j positive Kroom live A1 Bp ownsA ownsB writesA writesB aRect bRect
  have bEq:BcNative=Bc:=grants.2.2.2.2.1
  have aEq:ANative=ALo:=by dsimp only [ANative,ALo]; rw [bEq]
  have rightNative:∀z,H≤z → z≤BcNative-1 → guide (reached.tapeB z)=decide (z=BcNative-1):=by rw [bEq]; exact right
  have zeroNative:∀l:Fin k,∀z,H≤z → z≤BcNative-2 → texEpochLaneGuideRead X.C.D X.C.hPositive (reached.tapeB z) l.castSucc=false:=by rw [bEq]; exact zeroGuide
  have arithNative:∀i<u,let w:=reached.tapeB (ANative+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u):=by rw [aEq]; exact arith
  have indexNative:texSlotCounterValue u (fun i=>F.digit (reached.tapeB (ANative+Int.ofNat i)))=j:=by rw [aEq]; exact index
  have localRun:=texActualSelectedAnyMovingDecisionAtReachedMaterial hk X.C.pPositive X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.B.hB
    X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank reached s K j positive Kroom live A1 Bp ownsA ownsB writesA writesB
    atA atB rightNative zeroNative arithNative indexNative aRect bRect
  let prep:=texActualR6ConcreteFirstCounterMovingPreparationBanksMaterial hk X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb
    X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank
  let seed:=phaseSpliceView (0:Fin 20) reached
  let nativePaid:=1+(((BcNative-1)-H).toNat+1+(1+((BcNative-1)-1-ANative).toNat+1)+u)+(((BcNative-2)-H).toNat+1+1)
  have billEq:nativePaid=paid:=by dsimp only [nativePaid,paid,d,scan]; rw [bEq,aEq]
  have fields : (∀ t<nativePaid,(run prep.decision seed t).state≠(15:Fin 20)∧(run prep.decision seed t).state≠(19:Fin 20)) ∧
    (run prep.decision seed nativePaid).state=(if j+1=2^u then (19:Fin 20) else 15) ∧ (run prep.decision seed nativePaid).headA=Aj ∧
    (run prep.decision seed nativePaid).headB=H ∧ (run prep.decision seed nativePaid).tapeA=reached.tapeA ∧ (run prep.decision seed nativePaid).tapeB=reached.tapeB ∧
    (∀ t≤nativePaid,ownsA (run prep.decision seed t).headA∧ownsB (run prep.decision seed t).headB) ∧ j<2^u ∧ nativePaid≤(2*(k+10)+3)*m:=localRun
  rw [billEq] at fields
  obtain ⟨early,stop,a,b,tapeA,tapeB,visits,_live,bill⟩:=fields
  have mounted:=texActualSelectedEnlargedCompleteCoreCurrentDecisionWorkMaterial (K:=K)
    X.C.hPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr hs X.B.hinner X.C.D X.C.E hk
    source coins ordinal coin cursor latch ownsA ownsB old fallback T rootEntry X.blank X.coldB reached paid (decide (j+1=2^u)) mode early
    (by by_cases eq:j+1=2^u <;> simpa [eq] using stop) visits
  refine ⟨?_,mounted.2.2.2.1.trans a,mounted.2.2.2.2.1.trans b,mounted.2.1.trans tapeA,mounted.2.2.1.trans tapeB,
    mounted.2.2.2.2.2.1,mounted.2.2.2.2.2.2,bill⟩
  have modeOut:out.state=lift (if decide (j+1=2^u) then texActualR6MovingIncomingModeMaterial 0 W else texActualR6MovingSaverModeMaterial 0 W):=mounted.1
  exact modeOut.trans (congrArg lift (by by_cases last:j+1=2^u <;> simp [last]))

end TwoTapes.Physical.Preparation
