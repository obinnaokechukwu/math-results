module
public import WindowTexActualSelectedCompleteFixedFailedScanAndBranchFromPostFullPrefixMaterial
public import WindowTexActualObservedPaidSegmentMaterial
public import WindowTexActualSelectedCounterOldWordParentFieldsMaterial
public import WindowTexActualHeaderDigitObserverFactorsMaterial
public import WindowTexActualEnlargedMovingEndingGrantsMaterial
public import WindowTexActualFailedScanLateStationChartFromRawCustodyMaterial
public import WindowTexActualR6FailedScanAndFirstBranchMeasuredMaterialFromLowChart
public import WindowTexActualSelectedCodeThreeBranchSelectorFactorsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual selected failed scan and the physical subsequent branch, using native literal range1/7 rows of the already chosen fixed controller. No attained endpoint is a premise. -/
theorem texActualSelectedCompleteFixedFailedScanObservedSegmentMaterial {q k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (fixed:Fin 1) (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA counterWrite:Int → Prop)
    (s n:Nat)(positive:0<s)(Kroom:8≤K)(ordinary:1+n+1<2^texShortScale s)(A1 Bp:Int):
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
    let _guide:=fun w:Fin BSize=>decide (texRefinedActualFullBpRead X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr w=(1:Fin 2))
    let loB:=fun w:Fin BSize=>rulerLowBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld g0 w)))
    let hiB:=fun w:Fin BSize=>rulerHighBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld g0 w)))
    let nav:=texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    let low:=fun w=>rulerLowBit (unitRulerBits (nav w))
    let homeA:=fun w=>texSelectedAllocatorRawOrigin X.A.ha0 (nav w)
    let view:=fun w:Fin (TexEpochRecordGuideSize X.C.h*(8*(2*(X.C.p*(4*(4*(4*(4*(2*b)))))))))=>
      stationarySlotPayload (by decide:0<8) (stationarySlotOld g0 w)
    let _homeB:=fun w=>decide (stationarySlotPayload (h:=4) (by decide:0<2) (view w)=1)
    let P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let wrap (x:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let L:=2^s
    let m:=2^texShortExponent s
    let u:=texShortScale s
    let e:=texShortExponent s
    let slots:=2^u
    let stopped:=1+n
    let W0:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let Bc:=W0+Int.ofNat ((k+10+2)*m)
    let B0:=W0+Int.ofNat (((k+10+1)*m)-1)
    let ALo:=Bc-2-Int.ofNat (u-1)
    let maxA:=A1+Int.ofNat (slots*(K*m)-1)
    let liveMode:=lift (texActualR6CoreModeMaterial 0 W 4 ⟨0,by change 0<10; decide⟩)
    let returned:=lift (texActualR6ReturnedModeMaterial 0 W)
    ∀ (allocated:Configuration q A BSize)(reached:Configuration Q A BSize)(flagBase:Int → Fin A),
    reached.state=lift (texActualR6MovingFailedClearModeMaterial 0 W) →
    reached.headA=A1 → reached.headB=ALo →
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*L) → ownsB z∧counterWrite z) →
    (∀ i<slots,∀t<K*m,low (allocated.tapeA (A1+Int.ofNat (i*(K*m)+t)))=decide (t=0)) →
    (∀ t≤6*m,texEpochSlotOneWindowCap (flagBase (A1+Int.ofNat t))=decide (t=6*m)) →
    (∀ i≤n,texEpochSlotOneWindowCap (flagBase (A1+Int.ofNat ((1+i)*(K*m))))=decide (i=n)) →
    (∀ z,texEpochIncomingSlotProtected X.C.pPositive (reached.tapeA z)=texEpochIncomingSlotProtected X.C.pPositive (flagBase z)) →
    (∀ z,low (reached.tapeA z)=low (allocated.tapeA z)) →
    (∀ z,A1≤z → z≤maxA → homeA (reached.tapeA z)=decide (z=A1)) →
    (∀ i<m,loB (reached.tapeB (B0+Int.ofNat i))=decide (i=0)∧hiB (reached.tapeB (B0+Int.ofNat i))=decide (i+1=m)) →
    (∀ z,Bp≤z → z≤Bc-1 → texRefinedActualFullBpRead X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (reached.tapeB z)=if z=Bp∨z=Bc-1 then 1 else 0) →
    (∀ i<s,(texChildHeaderPackedWriter X.B.hd).last (unitRulerOld X.B.hr (stationarySlotOld g0 (reached.tapeB (Bp+Int.ofNat i))))=decide (i+1=s)) →
    (∀ i<e,let w:=texFixedSecondFirstShortShelf X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld g0 (reached.tapeB (Bp+Int.ofNat i)));
      unaryShortShelfActive X.B.hb w=true∧unaryShortShelfFirst w=decide (i=0)∧unaryShortShelfLast w=decide (i+1=e)) →
    (∀ i<u,let w:=reached.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) →
    let firstPaid:=(u+u)+(stopped*(1+(4*u+3+K*m))+1)
    let middle:=run S reached firstPaid
    let clock:=((Bc-1)-ALo).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u
    let tail:=clock+(1+K*m)
    let final:=run S reached (firstPaid+tail)
    firstPaid≤2*u+slots*((K+12)*m)+1 ∧
    final.state=liveMode ∧ final.headA=A1+Int.ofNat ((stopped+1)*(K*m)) ∧ final.headB=ALo ∧
    final.tapeA=reached.tapeA ∧
    (∀ z,F.oldWord (final.tapeB z)=F.oldWord (reached.tapeB z)) ∧
    (∀ z,(∀ i<u,z≠ALo+Int.ofNat i) → final.tapeB z=reached.tapeB z) ∧
    Work (firstPaid+tail) (wrap reached)=some (wrap final,
      texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 firstPaid++
      texTwoTapeOriginalQuietReports (run S middle) cursor ordinal 0 tail) ∧
    (∀ t≤firstPaid+tail,∀ z rs,Work t (wrap reached)=some (z,rs) → ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1)) ∧
    (∀ t≤firstPaid+tail,ownsA (run S reached t).headA∧ownsB (run S reached t).headB) ∧
    TexActualLatePhysicalChartMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.C.hPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hr
      liveMode returned allocated A1 maxA Bp Bc B0 ALo s e K m u (stopped+1) final ∧
    TexActualObservedPaidSegmentMaterial S (originalPaperPreDriver P) source coins wrap
      nav (texActualHeaderDigitObserveMaterial X.B.hd X.B.hr g0) returned ownsA ownsB reached (firstPaid+tail)
      (texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 firstPaid++
       texTwoTapeOriginalQuietReports (run S middle) cursor ordinal 0 tail) := by
  intro a b A BSize W pos close Q S lift zero g0 F guide loB hiB nav low homeA view homeB P wrap Work L m u e slots stopped W0 Bc B0 ALo maxA liveMode returned
    allocated reached flagBase mode atA atB aRect bRect paintedLow cap flags protectedFields guideHeld aChart oldShort fullGuide header shelf ruler
    firstPaid middle clock tail final
  have live:1+n<2^texShortScale s:=by omega
  obtain ⟨mp,_half,up,uCap,width,far,high,_sign,allB,allA,_homeLease,_stageGrant,arith,_grantA,_savedGrant⟩:=
    texActualEnlargedMovingEndingGrantsMaterial s k K n positive Kroom live A1 Bp ownsA ownsB writesA counterWrite aRect bRect
  have nonneg:0≤Int.ofNat (u-1):=Int.natCast_nonneg _
  have span:ALo≤Bc-1:=by omega
  have hW:W0≤W0+Int.ofNat (6*m):=Int.le_add_of_nonneg_right (Int.natCast_nonneg _)
  have near:W0≤ALo:=hW.trans far.le
  have headRange:Bp+Int.ofNat s≤ALo:=(Int.le_add_of_nonneg_right (Int.natCast_nonneg (4*L+1))).trans near
  have loA:Bp<ALo:=by
    have h:Int.ofNat 0<Int.ofNat (4*L+1):=Int.ofNat_lt.mpr (Nat.zero_lt_succ _)
    change (0:Int)<Int.ofNat (4*L+1) at h
    have bp:0≤Int.ofNat s:=Int.natCast_nonneg _
    change Bp+Int.ofNat s+Int.ofNat (4*L+1)≤ALo at near
    omega
  have right:∀ z,ALo≤z → z≤Bc-1 → guide (reached.tapeB z)=decide (z=Bc-1):=by
    intro z lo hi
    unfold guide
    rw [fullGuide z (loA.le.trans lo) hi]
    have ne:z≠Bp:=by omega
    simp only [ne,false_or]
    by_cases hit:z=Bc-1 <;> simp [hit]
  have factors:=texActualSelectedCodeThreeBranchSelectorFactorsMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.C.hPositive
    X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hr
  have bChart:∀z,Bp≤z → z≤ALo → homeB (F.oldWord (reached.tapeB z))=decide (z=Bp):=by
    intro z lo hi
    have h:homeB (F.oldWord (reached.tapeB z))=guide (reached.tapeB z):=factors.2.2.2.2 _
    rw [h]
    unfold guide
    rw [fullGuide z lo (hi.trans span)]
    have ne:z≠Bc-1:=by omega
    simp only [ne,or_false]
    by_cases hit:z=Bp <;> simp [hit]
  have corridor:∀ z,ALo≤z → z≤Bc-1 → ownsB z:=fun z lo hi=>(allB z (loA.le.trans lo) hi).1
  have wholeLease:∀i<slots,∀t<K*m,ownsA (A1+Int.ofNat (i*(K*m)+t)):=fun i hi t ht=>(allA i hi t ht).1
  have total:slots*(K*m)=K*L:=calc
    _=K*(slots*m):=by ac_rfl
    _=_:=congrArg (fun t:Nat=>K*t) width
  have aTop:maxA<A1+Int.ofNat (K*L):=by
    have nn:0<K*L:=Nat.mul_pos (by omega) (Nat.two_pow_pos _)
    change A1+Int.ofNat (slots*(K*m)-1)<A1+Int.ofNat (K*L)
    rw [total]
    exact Int.add_lt_add_left (Int.ofNat_lt.mpr (by omega)) _
  have aLease:∀ z,A1≤z → z≤maxA → ownsA z:=fun z lo hi=>(aRect z lo (hi.trans_lt aTop)).1
  have bLease:∀ z,Bp≤z → z≤ALo → ownsB z:=fun z lo hi=>(allB z lo (hi.trans span)).1
  obtain ⟨capPaid,_live,actual,_last⟩:=texActualSelectedCompleteFixedFailedScanAndBranchFromPostFullPrefixMaterial X hk K source coins fixed ordinal coin cursor latch ownsA ownsB counterWrite
    reached mode A1 Bp Bc ALo maxA ALo atA atB u m stopped up mp (by omega) uCap live high span
    n rfl flagBase cap flags protectedFields right ruler A1 allocated paintedLow rfl guideHeld rfl corridor arith wholeLease
    ⟨loA.le,le_rfl⟩ aChart bChart aLease bLease
  obtain ⟨modeF,atAF,atBF,echoA,oldB,outside,marks,index,work,workVisits,visits,proper,fields,prefixWork⟩:=actual ordinary
  have shortNow:∀ i<m,let w:=stationarySlotOld g0 (reached.tapeB (B0+Int.ofNat i));
    rulerLowBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr w))=decide (i=0)∧
    rulerHighBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr w))=decide (i+1=m):=oldShort
  have scale:e≤s:=by dsimp only [e,texShortExponent]; omega
  have chart:=texActualFailedScanLateStationChartFromRawCustodyMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.C.hPositive
    X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hr liveMode returned allocated reached final A1 maxA Bp Bc B0 ALo
      s e K m u (stopped+1) up scale headRange high
      guideHeld aChart shortNow fullGuide header shelf echoA oldB outside marks ordinary modeF atAF atBF index
  have obs:TexActualObservedPaidSegmentMaterial S (originalPaperPreDriver P) source coins wrap
      nav (texActualHeaderDigitObserveMaterial X.B.hd X.B.hr g0) returned ownsA ownsB reached (firstPaid+tail)
      (texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 firstPaid++
       texTwoTapeOriginalQuietReports (run S middle) cursor ordinal 0 tail):=by
    refine ⟨work,prefixWork,visits,proper,?_,?_⟩
    · intro t ht z
      exact congrArg nav (congrFun (fields t ht).1 z)
    · intro t ht z
      have held:=texActualSelectedCounterOldWordParentFieldsMaterial (a:=a) X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive
        ((run S reached t).tapeB z) (reached.tapeB z) ((fields t ht).2 z)
      exact Prod.ext held.1 held.2.1
  exact ⟨capPaid,modeF,atAF,atBF,echoA,oldB,outside,work,workVisits,visits,chart,obs⟩

end TwoTapes.Physical.Preparation
