module
public import WindowTexActualSelectedCompleteFixedMovingShiftedPacketFromReturnedChartsMaterialCompact
public import WindowTexActualSelectedCompleteFixedMovingSuccessContinuationPacketFromShiftMaterialCompact
public import WindowTexActualSelectedCompleteFixedMovingSuccessContinuationOldAFromPacketMaterial
public import WindowTexActualMovingLiveHistoryFromActualSuccessPacketsMaterial
public import WindowTexActualMovingHeadTubeFromPhysicalIndexMaterial
public import WindowTexActualQuietPhysicalWorkConcatMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualSelectedCompleteFixedMovingFitShiftObservedPrefixMaterial
public import WindowTexActualMovingObservedQuietPrefixMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual selected ordinary passing moving sibling's continuation:
the genuine returned child, physically measured fit+shift, actual
success49 and actual next decision20 establish one complete next
live history on the same fixed program. The initial detector chart
is the one actual chosen measured detector, not a separate mark. -/
theorem texActualSelectedCompleteFixedMovingSuccessfulAdvanceMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (s n:Nat) (positive:0<s) (Kroom:8≤K) (more:1+n+1<2^texShortScale s) (A1 Bp:Int)
    (origin:Fin k→Int) (reverse:Fin k→Bool) (used:Fin k→Nat) (trail:Fin k→Int)
    (parent vin vout:TexActualVirtualRecordMaterial k g)
    (childCursor:Nat)(semanticRows:List (Fin k→Fin g))
    (actual:texActualVirtualRun source (2^texShortExponent s) childCursor vin=some (vout,semanticRows))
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
    let guide:=fun w:Fin BSize=>decide (texRefinedActualFullBpRead X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr w=1)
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
    let H:=W0+Int.ofNat (6*m)
    let saved:=W0+Int.ofNat (7*m+1)
    let j:=1+n
    let D0:=Bp+Int.ofNat s
    let center:=texActualMovingCenterAtMaterial origin reverse used n
    let Aj:=A1+Int.ofNat (j*(K*m))
    let _AjNext:=A1+Int.ofNat ((j+1)*(K*m))
    let low:=fun w:Fin A=>rulerLowBit (texActualDetectorFixedShortRead X.C.pPositive X.A.ha X.A.hA w)
    let high:=fun w:Fin A=>rulerHighBit (texActualDetectorFixedShortRead X.C.pPositive X.A.ha X.A.hA w)
    let fitBank:=texActualR6MovingFitBankMaterial hk X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E low high
    let modeF:=fun i:Fin (texActualDetectorAllFitCount k)=>lift (texActualR6MovingFitModeMaterial 0 W rfl i)
    let fitMode:=modeF ⟨0,Nat.mul_pos (by decide:0<90) (Nat.succ_pos (k-1))⟩
    let target:=lift (texActualR6MovingSaverModeMaterial 0 W)
    let nextTarget:=lift (if j+2=2^u then texActualR6MovingIncomingModeMaterial 0 W else texActualR6MovingSaverModeMaterial 0 W)
    ∀ (reference before resumed returned:Configuration Q A BSize)(referenceB:Int→Fin BSize)(returnPaid:Nat),
    TexActualMovingLiveHistoryFullReferenceMaterial X.A.ha0 X.C.pPositive X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank
      target A1 Bp D0 W0 Bc B0 ALo K L m u e n parent vin origin reverse used trail reference.tapeA referenceB before →
    TexActualMovingReturnedPhysicalStageMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB
      X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank fitMode true
      Aj W0 Bc B0 ALo m u e j K returnPaid center reverse used vout before resumed returned →
    (∀z,z<Aj∨Aj+Int.ofNat (K*m)≤z → returned.tapeA z=before.tapeA z) →
    (∀z,rulerLowBit (unitRulerBits (nav (returned.tapeA z)))=rulerLowBit (unitRulerBits (nav (reference.tapeA z)))) →
    (∀z,A1≤z → z<A1+Int.ofNat (K*L) → texActualRetainedOriginReadMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive (returned.tapeA z)=decide (z=A1)) →
    (∀z,z<W0 → returned.tapeB z=before.tapeB z) →
    (∀z,Bp≤z → z≤Bc-2 → guide (returned.tapeB z)=decide (z=Bp)) →
    (∀z,W0≤z → z≤Bc-2 → z≠saved → texEpochRecordLeftRead X.C.hPositive (returned.tapeB z)=decide (z=W0)) →
    (∀z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*L) → ownsB z∧writesB z) →
    ∀head:Fin k→Nat,
    let fitBase:=phaseSpliceView (0:Fin 90) returned
    let fitCost:=fun l:Fin k=>texOriginalActualFitLanePaid m (used l)
    let fitPaid:=texActualLaneClockMaterial fitCost k
    let fitOut:=run fitBank (texActualFixedLanePrefixSeedMaterial fitBase (k-1)) fitPaid
    let tested:=phaseSpliceView (texOriginalActualFitStickyLaunch false) fitOut
    texOriginalActualFitPrefixFailed m used head k=false →
    (∀ l,head l≤6*m) →
    (∀ l i,i≤6*m→(texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E
      (stationarySlotOld gr (returned.tapeB (W0+Int.ofNat i))) l).2=decide (i=head l)) →
    (∀ l,(2*m+used l≤head l∧head l≤4*m+used l)↔
      (texActualSignedShiftedCenterMaterial center reverse used l-Int.ofNat m≤vout.head l∧
       vout.head l≤texActualSignedShiftedCenterMaterial center reverse used l+Int.ofNat m)) →
    TexActualSignedWindowChartMaterial W0 m center reverse
      (fun w l=>(texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E (stationarySlotOld gr w) l).1)
      (fun w l=>(texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E (stationarySlotOld gr w) l).2) fitBase vout →
    (∀ l i,i<m→texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E
      (stationarySlotOld gr (returned.tapeB (saved+Int.ofNat i))) l=
      (if i<used l then (texEpochIncomingSlotDatum X.C.pPositive X.C.E (before.tapeA (Aj+Int.ofNat i)) l).1 else X.blank,decide (i<used l))) →
    (∀ z,W0≤z→z≤Bc-1→guide (returned.tapeB z)=decide (z=Bc-1)) →
    (∀ z,W0≤z→z≤W0+Int.ofNat (8*m)→texEpochLaneGuideRead X.C.D X.C.hPositive (returned.tapeB z) (Fin.last k)=decide (z=H)) →
    (∀ z,W0≤z→z≤H→texEpochRecordLeftRead X.C.hPositive (returned.tapeB z)=decide (z=W0)) →
    (∀ i≤m+1,texEpochRecordLeftRead X.C.hPositive (returned.tapeB (H+Int.ofNat i))=decide (i=m+1)) →
    TexActualDetectorFitPrefixChart X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E Aj W0 m used head fitBase k tested →
    let Aobs:=fun w=>consumedPackedKeepB X.A.ha0 (texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive w)
    let Bobs:=texActualHeaderDigitObserveMaterial X.B.hd X.B.hr gr
    let parentReturned:=lift (texActualR6ReturnedModeMaterial 0 W)
    ∃ (out:Configuration Q A BSize)(tailPaid:Nat)(fitClock shiftClock successClock decisionClock:Nat),
    out=run S returned tailPaid ∧ tailPaid=fitClock+shiftClock+successClock+decisionClock ∧
    fitClock≤k*(40*m) ∧ shiftClock≤k*((2*(k+10)+82)*m) ∧ successClock≤(2*(k+10)+K+28)*m ∧ decisionClock≤(2*(k+10)+3)*m ∧
    (∀t≤tailPaid,Work t (wrap returned)=some (wrap (run S returned t),texTwoTapeOriginalQuietReports (run S returned) cursor ordinal 0 t)) ∧
    TexActualMovingLiveHistoryFullReferenceMaterial X.A.ha0 X.C.pPositive X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank
      nextTarget A1 Bp D0 W0 Bc B0 ALo K L m u e (n+1) parent vout origin reverse used trail reference.tapeA referenceB out ∧
    TexActualMovingObservedQuietPrefixMaterial S ownsA ownsB Aobs Bobs parentReturned Bp s returned tailPaid :=by
  intro a b A BSize W pos close Q S P lift zero wrap Work gr F guide loB hiB nav lane L m u W0 Bc B0 e ALo H saved j D0 center Aj AjNext
    low high fitBank modeF fitMode target nextTarget reference before resumed returned referenceB returnPaid prior stage retOff retLow retHome retB retRawHome retLeft
    aRect bRect head fitBase fitCost fitPaid fitOut tested passed headCap marks criterion oldChart savedOut baseRight baseWall baseLeft baseSavedLeft fitChart Aobs Bobs parentReturned
  have live:j<2^u:=by
    change 1+n<2^texShortScale s
    omega
  have use:∀l,used l≤m:=by obtain ⟨priorHead,h⟩:=prior.inlet; exact h.usedBound
  have oldFit:∀l,center l-Int.ofNat m≤vin.head l∧vin.head l≤center l+Int.ofNat m:=by
    obtain ⟨priorHead,h⟩:=prior.inlet
    exact texActualMovingHeadTubeFromPhysicalIndexMaterial center vin.head reverse priorHead m h.headBound h.headValue
  have nextFit:=texActualMovingPassingFitNextTubeMaterial center vout.head reverse used head m passed criterion
  have shiftResult:=texActualSelectedCompleteFixedMovingShiftedPacketFromReturnedChartsMaterialCompact X hk K source coins s j positive Kroom live A1 Bp
    used head center reverse vin vout childCursor semanticRows actual ordinal coin cursor latch ownsA ownsB writesA writesB
    before resumed returned returnPaid stage more prior.future use headCap passed marks savedOut baseRight baseWall baseLeft baseSavedLeft oldFit oldChart aRect bRect fitChart retRawHome
  let shift:=Classical.choose shiftResult
  have shiftCut:=(Classical.choose_spec shiftResult).1
  have shiftDates:=(Classical.choose_spec shiftResult).2
  have nextResult:=texActualSelectedCompleteFixedMovingSuccessContinuationPacketFromShiftMaterialCompact X hk K source coins s j positive Kroom more A1 Bp
    center reverse used vout ordinal coin cursor latch ownsA ownsB writesA writesB reference returned shift prior.referenceLow retLow retLeft aRect bRect
  let next:=Classical.choose nextResult
  have nextCut:=(Classical.choose_spec nextResult).1
  have nextObs:=(Classical.choose_spec nextResult).2
  have oldA:=texActualSelectedCompleteFixedMovingSuccessContinuationOldAFromPacketMaterial X hk K source coins s j positive Kroom more A1 Bp
    center reverse used vout ordinal coin cursor latch ownsA ownsB writesA writesB reference returned shift prior.referenceLow retLow retLeft aRect bRect next nextCut
  have retShort(i:Nat)(hi:i<m):rulerHighBit (texActualDetectorFixedShortRead X.C.pPositive X.A.ha X.A.hA (returned.tapeA (Aj+Int.ofNat i)))=decide (i+1=m):=
    (stage.nav i (hi.trans (show m<K*m by simpa only [Nat.one_mul] using (Nat.mul_lt_mul_of_pos_right (show 1<K by omega) (Nat.two_pow_pos e))))).2.2.2.2
  have retHeader:let Hdr:=texActualLateMovingFullHeaderWriterMaterial X.B.hd X.B.hr gr
      (∀i<e,let w:=returned.tapeB (Bc+Int.ofNat i);Hdr.token w=true∧Hdr.first w=decide (i=0)∧Hdr.last w=decide (i+1=e))∧
      (e=0→Hdr.token (returned.tapeB Bc)=false):=by
    refine ⟨?_,?_⟩
    · intro i hi
      have h:=stage.headerHeld (Bc+Int.ofNat i) (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _)))
      have prior:=stage.resumeHeader.1 i hi
      exact ⟨(congrArg Prod.fst h).trans prior.1,(congrArg (fun x=>x.2.1) h).trans prior.2.1,(congrArg (fun x=>x.2.2) h).trans prior.2.2⟩
    · intro h
      exact (congrArg Prod.fst (stage.headerHeld Bc le_rfl)).trans (stage.resumeHeader.2 h)
  have homeLt:Bp<W0:=by
    change Bp<Bp+Int.ofNat s+Int.ofNat (4*L+1)
    have pp:0<Int.ofNat (4*L+1):=Int.ofNat_lt.mpr (Nat.zero_lt_succ _)
    exact (Int.le_add_of_nonneg_right (Int.natCast_nonneg s)).trans_lt (Int.lt_add_of_pos_right _ pp)
  have nextCenter:texActualSignedShiftedCenterMaterial center reverse used=texActualMovingCenterAtMaterial origin reverse used (n+1):=
    texActualMovingCenterAtSuccMaterial origin reverse used n
  have nextFitReal:=nextFit
  rw [nextCenter] at nextFitReal
  have shiftA(z:Int)(h:z<Aj∨Aj+Int.ofNat (K*m)≤z):shift.out.tapeA z=returned.tapeA z:=
    (congrArg (fun c:Configuration Q A BSize=>c.tapeA z) shiftCut.outEq).trans (shiftCut.aExterior _ le_rfl z h)
  have shiftB(z:Int)(h:z<W0):shift.out.tapeB z=returned.tapeB z:=
    (congrArg (fun c:Configuration Q A BSize=>c.tapeB z) shiftCut.outEq).trans (shiftCut.bExterior _ le_rfl z h)
  have nextHistory:=texActualMovingLiveHistoryFromActualSuccessPacketsMaterial X.A.ha0 X.C.pPositive X.A.hN X.A.hw X.A.ha X.A.hA
    X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank
    target (lift (texActualR6MovingSuccessEntryMaterial 0 W rfl)) nextTarget A1 Bp D0 W0 Bc B0 ALo K L m u e n parent vin vout origin reverse used trail
    reference.tapeA referenceB before returned prior more (Nat.two_pow_pos e) Kroom rfl rfl homeLt source childCursor semanticRows actual oldFit
    nextFitReal
    retOff retLow retHome retB retShort retHeader shift shiftA shiftB next oldA
  have join1:=texActualQuietPhysicalWorkConcatEveryPrefixMaterial S returned (originalPaperPreDriver P) source coins wrap cursor ordinal
    (shift.fitPaid+shift.shiftPaid) next.successPaid shiftCut.work (by rw [←shiftCut.outEq]; exact nextCut.successWork)
  have readyEq:next.ready=run S returned (shift.fitPaid+shift.shiftPaid+next.successPaid):=by
    calc
      next.ready=run S shift.out next.successPaid:=nextCut.readyEq
      _=run S (run S returned (shift.fitPaid+shift.shiftPaid)) next.successPaid:=
        congrArg (fun c:Configuration Q A BSize=>run S c next.successPaid) shiftCut.outEq
      _=run S returned (shift.fitPaid+shift.shiftPaid+next.successPaid):=
        (texActualPhysicalRunAddMaterial S returned (shift.fitPaid+shift.shiftPaid) next.successPaid).symm
  have join2:=texActualQuietPhysicalWorkConcatEveryPrefixMaterial S returned (originalPaperPreDriver P) source coins wrap cursor ordinal
    (shift.fitPaid+shift.shiftPaid+next.successPaid) next.decisionPaid join1 (by rw [←readyEq]; exact nextCut.decisionWork)
  have outEq:next.out=run S returned (shift.fitPaid+shift.shiftPaid+next.successPaid+next.decisionPaid):=by
    calc
      next.out=run S next.ready next.decisionPaid:=nextCut.outEq
      _=run S (run S returned (shift.fitPaid+shift.shiftPaid+next.successPaid)) next.decisionPaid:=
        congrArg (fun c:Configuration Q A BSize=>run S c next.decisionPaid) readyEq
      _=run S returned (shift.fitPaid+shift.shiftPaid+next.successPaid+next.decisionPaid):=
        (texActualPhysicalRunAddMaterial S returned (shift.fitPaid+shift.shiftPaid+next.successPaid) next.decisionPaid).symm
  have shiftFields:=texActualSelectedCompleteFixedMovingFitShiftObservedPrefixMaterial X hk K source coins s j positive Kroom live A1 Bp
    used head center reverse vin vout childCursor semanticRows actual ordinal coin cursor latch ownsA ownsB writesA writesB
    before resumed returned returnPaid stage more prior.future use headCap passed marks savedOut baseRight baseWall baseLeft baseSavedLeft oldFit oldChart aRect bRect
  have shiftObs:TexActualMovingObservedQuietPrefixMaterial S ownsA ownsB Aobs Bobs parentReturned Bp s returned (shift.fitPaid+shift.shiftPaid):=by
    refine ⟨shiftCut.visits,?_,?_,?_⟩
    · intro t ht z
      rw [shiftDates.1,shiftDates.2] at ht
      exact congrArg (consumedPackedKeepB X.A.ha0) ((shiftFields t ht).1 z)
    · intro t ht i hi
      rw [shiftDates.1,shiftDates.2] at ht
      have lower:Bp+Int.ofNat i<W0:=by
        have ii:Int.ofNat i<Int.ofNat s:=Int.ofNat_lt.mpr hi
        have p:0<Int.ofNat (4*L+1):=Int.ofNat_lt.mpr (Nat.zero_lt_succ _)
        change Bp+Int.ofNat i<Bp+Int.ofNat s+Int.ofNat (4*L+1)
        exact (Int.add_lt_add_left ii Bp).trans (Int.lt_add_of_pos_right _ p)
      exact congrArg Bobs ((shiftFields t ht).2.1 _ lower)
    · intro t ht
      rw [shiftDates.1,shiftDates.2] at ht
      exact (shiftFields t ht).2.2
  have successObs:=nextObs.1
  have decisionObs:=nextObs.2
  have obs1:=texActualMovingObservedQuietPrefixJoinMaterial S ownsA ownsB Aobs Bobs parentReturned Bp s returned
    (shift.fitPaid+shift.shiftPaid) next.successPaid shiftObs (by rw [←shiftCut.outEq]; exact successObs)
  have obs2:=texActualMovingObservedQuietPrefixJoinMaterial S ownsA ownsB Aobs Bobs parentReturned Bp s returned
    (shift.fitPaid+shift.shiftPaid+next.successPaid) next.decisionPaid obs1 (by rw [←readyEq]; exact decisionObs)
  exact ⟨next.out,shift.fitPaid+shift.shiftPaid+next.successPaid+next.decisionPaid,shift.fitPaid,shift.shiftPaid,next.successPaid,next.decisionPaid,
    outEq,rfl,shift.fitCap,shift.shiftCap,next.successCap,next.decisionCap,join2,nextHistory,obs2⟩

end TwoTapes.Physical.Preparation
