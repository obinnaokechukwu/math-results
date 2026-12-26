module
public import WindowTexActualR6FailedScanAndFirstBranchFullPrefixFromLowChartMaterial
public import WindowTexActualSelectedCompleteFixedLateRangeOneSevenRowsMaterial
public import WindowTexActualR6FailedScanAndFirstBranchMeasuredMaterialFromLowChart
public import WindowTexActualSelectedCodeThreeBranchSelectorFactorsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual selected failed scan and the physical subsequent branch, using native literal range1/7 rows of the already chosen fixed controller. No attained endpoint is a premise. -/
theorem texActualSelectedCompleteFixedFailedScanAndBranchFromPostFullPrefixMaterial {q k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (fixed:Fin 1) (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB counterWrite:Int→Prop):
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
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let _zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let g0:=texEpochRecordGuidePos X.C.hPositive
    let F:=texActualOuterGuideSlotCounterLens g0 (texFixedAllocatorLensWithAncestors X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr)
    let guide:=fun w:Fin BSize=>decide (texRefinedActualFullBpRead X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr w=(1:Fin 2))
    let loB:=fun w:Fin BSize=>rulerLowBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld g0 w)))
    let hiB:=fun w:Fin BSize=>rulerHighBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld g0 w)))
    let nav:=texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    let low:=fun w=>rulerLowBit (unitRulerBits (nav w))
    let homeA:=fun w=>texSelectedAllocatorRawOrigin X.A.ha0 (nav w)
    let view:=fun w:Fin (TexEpochRecordGuideSize X.C.h*(8*(2*(X.C.p*(4*(4*(4*(4*(2*b)))))))))=>
      stationarySlotPayload (by decide:0<8) (stationarySlotOld g0 w)
    let homeB:=fun w=>decide (stationarySlotPayload (h:=4) (by decide:0<2) (view w)=1)
    let shortLoB:=fun w=>rulerLowBit (stationarySlotOld (h:=4) (by decide:0<2) (view w))
    let shortHiB:=fun w=>rulerHighBit (stationarySlotOld (h:=4) (by decide:0<2) (view w))
    let oldHome:=texActualSelectedLateCodeThreeOldHomeReadMaterial X.B.h0 X.B.hc X.B.hb X.B.hB
    let blank:=X.C.E.symm (fun _=>(X.blank,false))
    let C:=texActualLateCodeThreeSelectedBanksMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.B.hd X.B.hh X.B.hr g0 X.C.E blank F shortLoB shortHiB oldHome
    let base:=texActualSelectedCompleteFixedCoreFallbackMaterial (texActualR6CoreExtraMaterial W) A BSize
    let R2:=texActualR6LateRangeTwoDirectMaterial W
      (texActualR6SelectedLateRangeTwoConcreteBanksMaterial W X.C.pPositive X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive hk X.C.E) base
    let R3:=texActualR6LateRangeThreeDirectMaterial W X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive loB hiB R2
    let failed:=texActualR6FailedLateContinuationDirectMaterial W X.A.hw X.A.ha X.A.hA X.C.pPositive F loB hiB guide low homeA texEpochSlotOneWindowCap homeB R3
    let _late:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C failed
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) X.A.ha X.B.hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let baseCodec:=texPreparedBankCountCodec X.A.hA X.C.pPositive X.B.hB X.C.pPositive X.B.hd X.B.hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec baseCodec X.C.hPositive)
    let V:=texNestedChildRecordView X.C.pPositive
      (⟨fun d l=>(X.C.E d l).1,fun d l=>(X.C.E d l).2⟩ : TexStationaryRecordView X.C.p k g)
    let read:=fun w j=>V.symbol (U.keepB w) j
    let put:=texActualSharedUnitPutMaterial X.C.pPositive X.B.hd X.B.hh X.B.hr g0 X.C.E
    let _unit:=texActualEpochFixedUnitBankMaterial (a:=A) X.blank read put
    let _launch:=texActualEpochFixedUnitLaunchMaterial X.coldB
    let _workHigh:=fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead X.A.ha X.A.hA X.C.pPositive (stationarySlotOld (by decide:0<2) w)))
    let P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let wrap (x:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    ∀ (reached:Configuration Q A BSize)
    (atMode:reached.state=lift (texActualR6MovingFailedClearModeMaterial 0 W))
    (A1 Bp Bc ALo maxA maxB : Int) (atA : reached.headA=A1) (atB : reached.headB=ALo)
    (u m stopped : Nat) (up : 0<u) (mp : 0<m) (kp : 0<K) (uScale : u≤2*m)
    (stopLive : stopped<2^u) (high : ALo+Int.ofNat (u-1)=Bc-2) (span : ALo≤Bc-1)
    (nStopped:Nat) (stoppedEq:stopped=1+nStopped)
    (flagBase:Int→Fin A)
    (cap:∀ t≤6*m,texEpochSlotOneWindowCap (flagBase (A1+Int.ofNat t))=decide (t=6*m))
    (flags:∀ i≤nStopped,texEpochSlotOneWindowCap (flagBase (A1+Int.ofNat ((1+i)*(K*m))))=decide (i=nStopped))
    (protectedFields:∀ z,texEpochIncomingSlotProtected X.C.pPositive (reached.tapeA z)=texEpochIncomingSlotProtected X.C.pPositive (flagBase z))
    (rightChart : ∀ z,ALo≤z→z≤Bc-1→guide (reached.tapeB z)=decide (z=Bc-1))
    (ruler : ∀ i<u,let w:=reached.tapeB (ALo+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (allocatedBase : Int) (allocated : Configuration q A BSize)
    (paintedLow : ∀ i<2^u,∀ t<K*m,low (allocated.tapeA (allocatedBase+Int.ofNat (i*(K*m)+t)))=decide (t=0))
    (allocBase : allocatedBase=A1) (guideHeld : ∀ z,low (reached.tapeA z)=low (allocated.tapeA z))
    (allocMax : maxA=A1+Int.ofNat ((2^u)*(K*m)-1))
    (corridor : ∀ z,ALo≤z → z≤Bc-1 → ownsB z)
    (arith : ∀ i<u,ownsB (ALo+Int.ofNat i) ∧ counterWrite (ALo+Int.ofNat i))
    (wholeLease : ∀ i<2^u,∀ t<K*m,ownsA (allocatedBase+Int.ofNat (i*(K*m)+t)))
    (bRange : Bp≤ALo ∧ ALo≤maxB)
    (aChart : ∀ z,A1≤z→z≤maxA→homeA (reached.tapeA z)=decide (z=A1))
    (bChart : ∀ z,Bp≤z→z≤maxB→homeB (F.oldWord (reached.tapeB z))=decide (z=Bp))
    (aLease : ∀ z,A1≤z → z≤maxA → ownsA z) (bLease : ∀ z,Bp≤z → z≤maxB → ownsB z),
    let firstPaid:=(u+u)+(stopped*(1+(4*u+3+K*m))+1)
    let middle:=run S reached firstPaid
    let clock:=((Bc-1)-ALo).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u
    let homeTime:=(middle.headA-A1).toNat+1+((ALo-Bp).toNat+1)
    firstPaid≤2*u+(2^u)*((K+12)*m)+1 ∧ stopped<2^u ∧
    (stopped+1<2^u → let tail:=clock+(1+K*m);let final:=run S reached (firstPaid+tail);
      final.state=lift (texActualR6CoreModeMaterial 0 W 4 ⟨0,by change 0<10; decide⟩) ∧
      final.headA=allocatedBase+Int.ofNat ((stopped+1)*(K*m)) ∧ final.headB=ALo ∧
      final.tapeA=reached.tapeA ∧
      (∀ z,F.oldWord (final.tapeB z)=F.oldWord (reached.tapeB z)) ∧
      (∀ z,(∀ i<u,z≠ALo+Int.ofNat i)→final.tapeB z=reached.tapeB z) ∧
      (∀ i<u,let w:=final.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
      texSlotCounterValue u (fun i=>F.digit (final.tapeB (ALo+Int.ofNat i)))=stopped+1 ∧
      Work (firstPaid+tail) (wrap reached)=some (wrap final,
        texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 firstPaid++
        texTwoTapeOriginalQuietReports (run S middle) cursor ordinal 0 tail) ∧
      (∀ t≤firstPaid+tail,∀ z rs,Work t (wrap reached)=some (z,rs) → ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) ∧
      (∀ t≤firstPaid+tail,ownsA (run S reached t).headA ∧ ownsB (run S reached t).headB) ∧
      (∀ t<firstPaid+tail,(run S reached t).state≠lift (texActualR6ReturnedModeMaterial 0 W)) ∧
      (∀ t≤firstPaid+tail,(run S reached t).tapeA=reached.tapeA ∧ ∀ z,F.oldWord ((run S reached t).tapeB z)=F.oldWord (reached.tapeB z)) ∧
      ∀ t≤firstPaid+tail,∃ rs,Work t (wrap reached)=some (wrap (run S reached t),rs)) ∧
    (stopped+1=2^u → let tail:=clock+homeTime;let final:=run S reached (firstPaid+tail);
      final.state=lift (texActualR6ReturnedModeMaterial 0 W) ∧ final.headA=A1 ∧ final.headB=Bp ∧
      final.tapeA=reached.tapeA ∧
      (∀ z,F.oldWord (final.tapeB z)=F.oldWord (reached.tapeB z)) ∧
      (∀ z,(∀ i<u,z≠ALo+Int.ofNat i)→final.tapeB z=reached.tapeB z) ∧
      (∀ i<u,let w:=final.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
      texSlotCounterValue u (fun i=>F.digit (final.tapeB (ALo+Int.ofNat i)))=0 ∧
      Work (firstPaid+tail) (wrap reached)=some (wrap final,
        texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 firstPaid++
        texTwoTapeOriginalQuietReports (run S middle) cursor ordinal 0 tail) ∧
      (∀ t≤firstPaid+tail,∀ z rs,Work t (wrap reached)=some (z,rs) → ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) ∧
      (∀ t≤firstPaid+tail,ownsA (run S reached t).headA ∧ ownsB (run S reached t).headB) ∧
      (∀ t<firstPaid+tail,(run S reached t).state≠lift (texActualR6ReturnedModeMaterial 0 W)) ∧
      (∀ t≤firstPaid+tail,(run S reached t).tapeA=reached.tapeA ∧ ∀ z,F.oldWord ((run S reached t).tapeB z)=F.oldWord (reached.tapeB z)) ∧
      ∀ t≤firstPaid+tail,∃ rs,Work t (wrap reached)=some (wrap (run S reached t),rs))
 := by
  intro a b A BSize W pos close Q S lift zero g0 F guide loB hiB nav low homeA view homeB shortLoB shortHiB oldHome blank C base R2 R3 failed late
    raw baseCodec U V read put unit launch workHigh P wrap Work reached atMode A1 Bp Bc ALo maxA maxB atA atB u m stopped up mp kp uScale
    stopLive high span nStopped stoppedEq flagBase cap flags protectedFields rightChart ruler allocatedBase allocated paintedLow allocBase guideHeld
    allocMax corridor arith wholeLease bRange aChart bChart aLease bLease firstPaid middle clock homeTime
  have rows:=texActualSelectedCompleteFixedLateRangeOneSevenRowsMaterial X hk K
  have factors:=texActualSelectedCodeThreeBranchSelectorFactorsMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.C.hPositive
    X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hr
  exact texActualR6FailedScanAndFirstBranchFullPrefixFromLowChartMaterial W hk C X.A.hw X.A.ha X.A.hA X.C.pPositive loB hiB R3 lift (texActualEpochSentinelOldModeInjectiveMaterial pos.count close.count) S zero
    (lift (texActualR6ReturnedModeMaterial 0 W)) F guide low homeA texEpochSlotOneWindowCap homeB rows.2.2.1 rows.2.2.2
    homeB (fun w=>(factors.2.2.2.2 w).symm) reached atMode A1 Bp Bc ALo maxA maxB atA atB u K m stopped up mp kp uScale stopLive high span
    nStopped stoppedEq flagBase cap flags protectedFields (fun _=>rfl) rightChart ruler allocatedBase allocated paintedLow allocBase guideHeld allocMax
    ownsA ownsB counterWrite corridor arith wholeLease bRange aChart bChart aLease bLease rows.1 rows.2.1 launch workHigh unit fixed source coins ordinal coin cursor latch

end TwoTapes.Physical.Preparation
