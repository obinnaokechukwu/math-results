module
public import WindowTexActualSelectedCompleteFixedDecodedProgramChoiceMaterial
public import WindowTexActualSelectedCompleteFixedMovingFitShiftRowsMaterial
public import WindowTexActualMovingFitMountedExactAtReachedMaterial
public import WindowTexActualDetectorToSuccessfulShiftCausalChainMaterial
public import WindowTexActualR6MountedFitShiftPaidKernelMaterial
public import WindowTexCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw
public import WindowTexActualEnlargedMovingSaverIncomingGrantsMaterial
public import WindowTexActualMovingWholeSlotRectGrantMaterial
public import WindowTexActualMovingStageObserversMaterial
public import WindowTexActualMovingPrePrefixFenceConcatMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- An actual physical A cell outside the visited head sequence
retains its complete word, independent of scratch writes. -/
theorem texActualMovingUnscannedAExteriorMaterial {q a b:Nat}
    (T:Table q a b) (c:Configuration q a b):
    ∀ t z,(∀ i<t,z≠(run T c i).headA)→(run T c t).tapeA z=c.tapeA z :=by
  intro t
  induction t with
  | zero => intro z _; rfl
  | succ t ih =>
    intro z off
    let x:=run T c t
    change overwrite x.tapeA x.headA (T x.state (x.tapeA x.headA) (x.tapeB x.headB)).writeA z=c.tapeA z
    rw [overwrite,ite_eq_right (off t (by omega))]
    exact ih z (fun i hi=>off i (by omega))

/-- The once-chosen complete physical program's actual range11 fit and
range12 shift rows. All later measured route choices already reside in
the same literal fixed rest below the bank; no alternative P or
assumed physical execution. -/
theorem texActualSelectedCompleteFixedMovingFitShiftSuccessAtReachedExteriorMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (s jSlot:Nat) (positive:0<s) (Kroom:8≤K) (live:jSlot<2^texShortScale s) (A1 Bp:Int)
    (used head:Fin k→Nat) (center:Fin k→Int) (reverse:Fin k→Bool)
    (vin vout:TexActualVirtualRecordMaterial k g) (childCursor:Nat) (semanticRows:List (Fin k→Fin g))
    (actual:texActualVirtualRun source (2^texShortExponent s) childCursor vin=some (vout,semanticRows))
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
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
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let wrap (z:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) z (0:Fin 1) ordinal coin cursor latch
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let _zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let _returned:=lift (texActualR6ReturnedModeMaterial 0 W)
    let gr:=texEpochRecordGuidePos X.C.hPositive
    let low:=fun w:Fin A=>rulerLowBit (texActualDetectorFixedShortRead X.C.pPositive X.A.ha X.A.hA w)
    let high:=fun w:Fin A=>rulerHighBit (texActualDetectorFixedShortRead X.C.pPositive X.A.ha X.A.hA w)
    let slotLow:=fun w:Fin A=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive w))
    let parentRight:=fun w:Fin BSize=>decide (texRefinedActualFullBpRead X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr w=(1:Fin 2))
    let loB:=fun w:Fin BSize=>rulerLowBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld gr w)))
    let hiB:=fun w:Fin BSize=>rulerHighBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld gr w)))
    let F:=texActualR6MovingFitBankMaterial hk X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E low high
    let L:=texOriginalActualAllSuccessfulShiftTable hk X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E slotLow high parentRight hiB loB
    let modeF:=fun i:Fin (texActualDetectorAllFitCount k)=>lift (texActualR6MovingFitModeMaterial 0 W rfl i)
    let outputF:=fun i:Fin (texActualDetectorAllFitCount k)=>lift (texActualR6MovingFitOutputMaterial 0 W rfl rfl rfl i)
    let _modeS:=fun i:Fin (texOriginalActualAllSuccessfulShiftCount k)=>lift (texActualR6MovingShiftModeMaterial 0 W rfl i)
    let outputS:=fun i:Fin (texOriginalActualAllSuccessfulShiftCount k)=>lift (texActualR6MovingShiftOutputMaterial 0 W rfl rfl i)
    let LSize:=2^s
    let m:=2^texShortExponent s
    let Aj:=A1+Int.ofNat (jSlot*(K*m))
    let W0:=Bp+Int.ofNat s+Int.ofNat (4*LSize+1)
    let H:=W0+Int.ofNat (6*m)
    let Bc:=W0+Int.ofNat ((k+10+2)*m)
    let initial:Fin (texActualDetectorAllFitCount k):=⟨0,Nat.mul_pos (by decide:0<90) (Nat.succ_pos (k-1))⟩
    ∀ x:Configuration Q A BSize,
    let base:=phaseSpliceView (0:Fin 90) x
    x.state=modeF initial → x.headA=Aj → x.headB=H →
    (∀ l,used l≤m) → (∀ l,head l≤6*m) →
    texOriginalActualFitPrefixFailed m used head k=false →
    (∀ i<m,let w:=x.tapeA (Aj+Int.ofNat i);low w=decide (i=0)∧high w=decide (i+1=m)) →
    (∀ l i,i≤6*m→(texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E
      (stationarySlotOld gr (x.tapeB (W0+Int.ofNat i))) l).2=decide (i=head l)) →
    (∀ l i,i<m→(texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E
      (stationarySlotOld gr (x.tapeB (W0+Int.ofNat (7*m+1)+Int.ofNat i))) l).2=decide (i<used l)) →
    (∀ i≤7*m,slotLow (x.tapeA (Aj+Int.ofNat i))=decide (i=0)) →
    (∀ i<m,let w:=x.tapeB (signedRulerAddress (Bc-2) .left i);hiB w=decide (i=0)∧loB w=decide (i+1=m)) →
    (∀ l:Fin k,∀ z,H<z→z≤Bc-2→texEpochLaneGuideRead X.C.D X.C.hPositive (x.tapeB z) l.castSucc=false) →
    (∀ z,W0≤z→z≤Bc-1→parentRight (x.tapeB z)=decide (z=Bc-1)) →
    (∀ z,W0≤z → z≤W0+Int.ofNat (8*m) → texEpochLaneGuideRead X.C.D X.C.hPositive (x.tapeB z) (Fin.last k)=decide (z=H)) →
    (∀ z,W0≤z→z≤H→texEpochRecordLeftRead X.C.hPositive (x.tapeB z)=decide (z=W0)) →
    (∀ i≤m+1,texEpochRecordLeftRead X.C.hPositive (x.tapeB (H+Int.ofNat i))=decide (i=m+1)) →
    (∀ l,center l-Int.ofNat m≤vin.head l∧vin.head l≤center l+Int.ofNat m) →
    TexActualSignedWindowChartMaterial W0 m center reverse
      (fun w l=>(texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E (stationarySlotOld gr w) l).1)
      (fun w l=>(texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E (stationarySlotOld gr w) l).2) base vout →
    (∀ l i,i<used l→(texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E
      (stationarySlotOld gr (x.tapeB (W0+Int.ofNat (7*m+1)+Int.ofNat i))) l).1=
        vin.data l (texActualSignedWindowColumnMaterial center reverse m (6*m+1+i) l)) →
    (∀ z,A1≤z → z<A1+Int.ofNat (K*LSize) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*LSize) → ownsB z∧writesB z) →
    let fitCost:=fun l:Fin k=>texOriginalActualFitLanePaid m (used l)
    let fitPaid:=texActualLaneClockMaterial fitCost k
    let FRun:=run F (texActualFixedLanePrefixSeedMaterial base (k-1))
    let d:=FRun fitPaid
    let tested:=phaseSpliceView (texOriginalActualFitStickyLaunch false) d
    let z:=phaseSpliceView (0:Fin 73) tested
    let shiftCost:=fun l:Fin k=>texOriginalActualSuccessfulShiftLanePaid W0 Bc m (used l)
    let shiftPaid:=texActualLaneClockMaterial shiftCost k
    let LRun:=run L (texActualFixedLanePrefixSeedMaterial z (k-1))
    let y:=LRun shiftPaid
    let finish:=phaseSpliceView (0:Fin 73) y
    let out:=run S x (fitPaid+shiftPaid)
    (∀ t≤fitPaid,run S x t=texActualMovingRetagCfgMaterial outputF (FRun t)) ∧
    (∀ t≤shiftPaid,run S x (fitPaid+t)=texActualMovingRetagCfgMaterial outputS (LRun t)) ∧
    out.state=lift (texActualR6MovingSuccessEntryMaterial 0 W rfl) ∧
    out.tapeA=finish.tapeA ∧ out.tapeB=finish.tapeB ∧ out.headA=finish.headA ∧ out.headB=finish.headB ∧
    (∀ t≤fitPaid+shiftPaid,Work t (wrap x)=some (wrap (run S x t),texTwoTapeOriginalQuietReports (run S x) cursor ordinal 0 t)) ∧
    (∀ t≤fitPaid+shiftPaid,ownsA (run S x t).headA∧ownsB (run S x t).headB) ∧
    fitPaid≤k*(40*m) ∧ shiftPaid≤k*((2*(k+10)+82)*m) ∧
    TexOriginalActualShiftPrefixChart X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.hPositive X.A.hA X.C.D X.C.E Aj W0 m used z k finish ∧
    TexActualSignedWindowChartMaterial W0 m (texActualSignedShiftedCenterMaterial center reverse used) reverse
      (fun w l=>(texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E (stationarySlotOld gr w) l).1)
      (fun w l=>(texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E (stationarySlotOld gr w) l).2) finish vout ∧
    (∀ l i,i<used l→texEpochIncomingSlotDatum X.C.pPositive X.C.E (out.tapeA (Aj+Int.ofNat i)) l=
      (vout.data l (texActualSignedWindowColumnMaterial center reverse m i l),true)) ∧
    (∀ l i,i<m→(texEpochIncomingSlotDatum X.C.pPositive X.C.E (out.tapeA (Aj+Int.ofNat i)) l).2=decide (i<used l)) ∧
    (∀ t≤fitPaid+shiftPaid,Aj≤(run S x t).headA∧(run S x t).headA<Aj+Int.ofNat (K*m)∧W0≤(run S x t).headB) ∧
    (∀ t≤fitPaid+shiftPaid,∀ z,z<Aj∨Aj+Int.ofNat (K*m)≤z → (run S x t).tapeA z=x.tapeA z) ∧
    (∀ t≤fitPaid+shiftPaid,∀ z,z<W0 → (run S x t).tapeB z=x.tapeB z) :=by
  intro a b A BSize W pos close Q S P Work wrap lift zero returned gr low high slotLow parentRight loB hiB F L modeF outputF modeS outputS
    LSize m Aj W0 H Bc initial x base mode atA atB usedCap headCap passed ruler mark saved baseLow baseB baseZero baseRight baseWall baseLeft baseSavedLeft
    oldFit oldChart savedGlyph aRect bRect
    fitCost fitPaid FRun d tested z shiftCost shiftPaid LRun y finish out
  let hp:=X.C.pPositive
  let hg:=X.C.hPositive
  let hd:=X.B.hd
  let hh:=X.B.hh
  let hr:=X.B.hr
  let hA:=X.A.hA
  let ha:=X.A.ha
  let hN:=X.A.hN
  let hw:=X.A.hw
  let D:=X.C.D
  let E:=X.C.E
  have lowRaw (x y:Fin A)(h:texPreparedChildRawA hA hp (stationarySlotOld (by decide:0<2) x)=
      texPreparedChildRawA hA hp (stationarySlotOld (by decide:0<2) y)):slotLow x=slotLow y:=by
    unfold slotLow texActualMovingStageNavReadMaterial texSelectedAllocatorNavRead texFixedActualOriginalWidthRead texFixedSecondARead
    rw [h]
  have highRaw (x y:Fin A)(h:texPreparedChildRawA hA hp (stationarySlotOld (by decide:0<2) x)=
      texPreparedChildRawA hA hp (stationarySlotOld (by decide:0<2) y)):high x=high y:=by
    unfold high texActualDetectorFixedShortRead texFixedSecondARead
    rw [h]
  have rightControl (x y:Fin BSize)(h:texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr x)=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr y)):parentRight x=parentRight y:=
    congrArg (fun w=>decide (w=(1:Fin 2))) (texCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw hg X.B.h0 X.B.hc X.B.hb hp X.B.hB hd hh hr x y h).2.2.2
  have lowFactors (x y:Fin A)(h:texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y):low x=low y:=
    congrArg rulerLowBit (texActualMovingStageObserversHeldMaterial hN hw ha hA hp x y h).1
  obtain ⟨mp,_half,_firstLease,leaseB,_sign,saveFit⟩:=
    texActualEnlargedMovingSaverIncomingGrantsMaterial s k K positive Kroom A1 Bp ownsA ownsB writesA writesB aRect bRect
  have aLease:=texActualMovingWholeSlotRectGrantMaterial s K jSlot live A1 ownsA writesA aRect
  have wGrant (i:Nat)(hi:i≤6*m):writesB (W0+Int.ofNat i):=
    (leaseB _ (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _)))
      ((Int.add_le_add_left (Int.ofNat_le.mpr (show i≤8*m by omega)) W0).trans saveFit)).2
  have bound:7*m<K*m:=Nat.mul_lt_mul_of_pos_right ((by decide:7<8).trans_le Kroom) mp
  have actualShift:=texActualDetectorToSuccessfulShiftCausalChainMaterial hk hp hd hh hr hg D E low slotLow high parentRight hiB loB hA lowRaw highRaw rightControl
    base Aj W0 Bc m (k+10) K used head mp usedCap (Nat.le_add_left 10 k) Kroom rfl headCap rfl atA atB lowFactors ruler mark passed saved
    baseLow (fun i hi=>(ruler i hi).2) baseB baseZero baseRight baseWall baseLeft baseSavedLeft center reverse vin vout source childCursor semanticRows actual
    oldFit oldChart savedGlyph
    (fun z=>ownsA z∧Aj≤z∧z<Aj+Int.ofNat (K*m)) (fun z=>ownsB z∧W0≤z) writesA writesB
    (fun i hi=>⟨(aLease i hi).1,Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _)),
      Int.add_lt_add_left (Int.ofNat_lt.mpr hi) _⟩)
    (fun i hi=>(aLease i (show i<K*m from (show i≤7*m by omega).trans_lt bound)).2)
    (fun i hi=>(aLease (m+i) (show m+i<K*m from (show m+i≤7*m by omega).trans_lt bound)).2)
    (fun z lo hi=>⟨(leaseB z lo hi).1,lo⟩) wGrant
  obtain ⟨fitEarly,fitHit,fitVisits,fitBill,shiftEarly,shiftHit,shiftVisits,shiftBill,shiftChart,nextChart,emitted,validity⟩:=actualShift
  have rows:=texActualSelectedCompleteFixedMovingFitShiftRowsMaterial X hk K
  have seedEq:=texActualMovingFitSeedAtReachedMaterial W rfl rfl rfl lift x mode
  have physics:=texActualR6MountedFitShiftPaidKernelMaterial W rfl rfl rfl lift S zero F L base fitPaid shiftPaid
    rows.2.2.1 rows.2.2.2 rows.1 rows.2.1 fitEarly fitHit shiftEarly shiftHit
  have fReplay (t:Nat)(ht:t≤fitPaid):run S x t=texActualMovingRetagCfgMaterial outputF (FRun t):=by
    have h:=physics.1 t ht
    rw [seedEq] at h
    exact h
  have sReplay (t:Nat)(ht:t≤shiftPaid):run S x (fitPaid+t)=texActualMovingRetagCfgMaterial outputS (LRun t):=by
    have h:=physics.2.1 t ht
    rw [seedEq] at h
    exact h
  have safe (t:Nat)(ht:t<fitPaid+shiftPaid):(run S x t).state≠zero:=by
    have h:=physics.2.2.1 t ht
    rw [seedEq] at h
    exact h
  have state:out.state=lift (texActualR6MovingSuccessEntryMaterial 0 W rfl):=by
    have h:=physics.2.2.2
    rw [seedEq] at h
    exact h
  have eq:=sReplay shiftPaid le_rfl
  have tapeA:out.tapeA=finish.tapeA:=congrArg Configuration.tapeA eq
  have tapeB:out.tapeB=finish.tapeB:=congrArg Configuration.tapeB eq
  have headA:out.headA=finish.headA:=congrArg Configuration.headA eq
  have headB:out.headB=finish.headB:=congrArg Configuration.headB eq
  let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha X.B.hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
  let C:=texPreparedBankCountCodec hA hp X.B.hB hp hd hr raw
  let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec C hg)
  let V:=texNestedChildRecordView hp (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView X.C.p k g)
  let read:=fun w l=>V.symbol (U.keepB w) l
  let put:=texActualSharedUnitPutMaterial hp hd hh hr gr E
  let unit:=texActualEpochFixedUnitBankMaterial (a:=A) X.blank read put
  let launch:=texActualEpochFixedUnitLaunchMaterial X.coldB
  let workHigh:=fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide:0<2) w)))
  have work:=texActualFixedOldQuietPhysicalPrefixMaterial S zero returned launch workHigh unit (0:Fin 1) x source coins ordinal coin cursor (fitPaid+shiftPaid) latch safe
  have visited (t:Nat)(ht:t≤fitPaid+shiftPaid):
      (ownsA (run S x t).headA∧Aj≤(run S x t).headA∧(run S x t).headA<Aj+Int.ofNat (K*m)) ∧
      (ownsB (run S x t).headB∧W0≤(run S x t).headB):=by
    by_cases first:t≤fitPaid
    · rw [fReplay t first]; exact fitVisits t first
    · let i:=t-fitPaid
      have date:t=fitPaid+i:=by dsimp only [i]; omega
      have cap:i≤shiftPaid:=by dsimp only [i]; omega
      rw [date,sReplay i cap]
      exact shiftVisits i cap
  refine ⟨fReplay,sReplay,state,tapeA,tapeB,headA,headB,work,
    (fun t ht=>⟨(visited t ht).1.1,(visited t ht).2.1⟩),fitBill,shiftBill,shiftChart,nextChart,?_,?_,
    (fun t ht=>⟨(visited t ht).1.2.1,(visited t ht).1.2.2,(visited t ht).2.2⟩),?_,?_⟩
  · intro l i hi
    rw [tapeA]
    exact emitted l i hi
  · intro l i hi
    rw [tapeA]
    exact validity l i hi
  · intro t ht z off
    apply texActualMovingUnscannedAExteriorMaterial S x t z
    intro i hi
    have actual:=visited i (by omega)
    rcases off with lo|upper
    · exact ne_of_lt (lo.trans_le actual.1.2.1)
    · exact ne_of_gt (actual.1.2.2.trans_le upper)
  · intro t ht z lo
    exact texRefinedUnscannedBExteriorMaterial S x t z (fun i hi=>ne_of_lt (lo.trans_le (visited i (by omega)).2.2))

end TwoTapes.Physical.Preparation
