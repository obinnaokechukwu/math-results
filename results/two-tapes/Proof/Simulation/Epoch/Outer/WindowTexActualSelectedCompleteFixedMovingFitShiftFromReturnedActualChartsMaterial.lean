module
public import WindowTexActualSelectedCompleteFixedMovingFitShiftSuccessAtReachedExteriorMaterial
public import WindowTexActualSelectedCompleteFixedMovingDetectorFromReturnedStageMaterial
public import WindowTexActualMovingSuccessCorridorCoordinatesMaterial
public import WindowTexActualMovingFutureIncomingAfterMeasuredSuccessMaterial
public import WindowTexActualEnlargedMovingReturnGrantsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The actual return supplies the physical ruler/cue inputs to the
real successful measured fit and all-lane shift. The detector's
actual chosen head/marks and saved glyphs are used at this same
returned configuration; no future physical chart is assumed. -/
theorem texActualSelectedCompleteFixedMovingFitShiftFromReturnedActualChartsMaterial {k g:Nat}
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
    let u:=texShortScale s
    let e:=texShortExponent s
    let B0:=W0+Int.ofNat ((k+10+1)*m-1)
    let ALo:=Bc-2-Int.ofNat (u-1)
    let initial:Fin (texActualDetectorAllFitCount k):=⟨0,Nat.mul_pos (by decide:0<90) (Nat.succ_pos (k-1))⟩
    ∀ (before resumed x:Configuration Q A BSize)(returnPaid:Nat),
    let base:=phaseSpliceView (0:Fin 90) x
    TexActualMovingReturnedPhysicalStageMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank
      (modeF initial) true Aj W0 Bc B0 ALo m u e jSlot K returnPaid center reverse used vout before resumed x →
    jSlot+1<2^u →
    TexActualMovingFutureIncomingMaterial X.C.pPositive X.C.E A1 K m (2^u) jSlot center reverse used X.blank vin before.tapeA →
    (∀ l,used l≤m) → (∀ l,head l≤6*m) →
    texOriginalActualFitPrefixFailed m used head k=false →
    (∀ l i,i≤6*m→(texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E
      (stationarySlotOld gr (x.tapeB (W0+Int.ofNat i))) l).2=decide (i=head l)) →
    (∀ l i,i<m→texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E
      (stationarySlotOld gr (x.tapeB (W0+Int.ofNat (7*m+1)+Int.ofNat i))) l=
      (if i<used l then (texEpochIncomingSlotDatum X.C.pPositive X.C.E (before.tapeA (Aj+Int.ofNat i)) l).1 else X.blank,decide (i<used l))) →
    (∀ z,W0≤z→z≤Bc-1→parentRight (x.tapeB z)=decide (z=Bc-1)) →
    (∀ z,W0≤z → z≤W0+Int.ofNat (8*m) → texEpochLaneGuideRead X.C.D X.C.hPositive (x.tapeB z) (Fin.last k)=decide (z=H)) →
    (∀ z,W0≤z→z≤H→texEpochRecordLeftRead X.C.hPositive (x.tapeB z)=decide (z=W0)) →
    (∀ i≤m+1,texEpochRecordLeftRead X.C.hPositive (x.tapeB (H+Int.ofNat i))=decide (i=m+1)) →
    (∀ l,center l-Int.ofNat m≤vin.head l∧vin.head l≤center l+Int.ofNat m) →
    TexActualSignedWindowChartMaterial W0 m center reverse
      (fun w l=>(texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E (stationarySlotOld gr w) l).1)
      (fun w l=>(texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E (stationarySlotOld gr w) l).2) base vout →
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
    LSize m Aj W0 H Bc u e B0 ALo initial before resumed x returnPaid base stage more future usedCap headCap passed marks savedOut
    baseRight baseWall baseLeft baseSavedLeft oldFit oldChart aRect bRect
  have mp:0<m:=Nat.two_pow_pos _
  have grants:=texActualEnlargedMovingReturnGrantsMaterial s k K jSlot positive Kroom live A1 Bp ownsA ownsB writesA writesB aRect bRect
  have up:0<u:=grants.2.2.1
  have uCap:u≤2*m:=grants.2.2.2.1
  have corridor:=texActualMovingSuccessCorridorCoordinatesMaterial k m u W0 mp up uCap
  have km:7*m<K*m:=Nat.mul_lt_mul_of_pos_right (by omega) mp
  have ruler (i:Nat)(hi:i<m):low (x.tapeA (Aj+Int.ofNat i))=decide (i=0)∧high (x.tapeA (Aj+Int.ofNat i))=decide (i+1=m):=by
    have h:=stage.nav i (hi.trans (show m<K*m by simpa only [Nat.one_mul] using (Nat.mul_lt_mul_of_pos_right (by omega : 1<K) mp)))
    exact ⟨h.2.2.2.1,h.2.2.2.2⟩
  have savedMarks (l:Fin k)(i:Nat)(hi:i<m):
      (texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E
      (stationarySlotOld gr (x.tapeB (W0+Int.ofNat (7*m+1)+Int.ofNat i))) l).2=decide (i<used l):=
    congrArg Prod.snd (savedOut l i hi)
  have baseLow (i:Nat)(hi:i≤7*m):slotLow (x.tapeA (Aj+Int.ofNat i))=decide (i=0):=(stage.nav i (hi.trans_lt km)).1
  have shortRead (i:Nat)(hi:i<m):
      hiB (x.tapeB (signedRulerAddress (Bc-2) .left i))=decide (i=0)∧
      loB (x.tapeB (signedRulerAddress (Bc-2) .left i))=decide (i+1=m):=by
    have addr:=corridor.2.2.2.2.2.2 i hi
    rw [addr]
    have ii:m-1-i<m:=by omega
    have bound:=corridor.2.1 (m-1-i) ii
    rw [stage.off _ ⟨bound.2,Or.inr bound.1⟩]
    have chart:=stage.resumeShort (m-1-i) ii
    refine ⟨chart.2.trans ?_,chart.1.trans ?_⟩
    · apply decide_eq_decide.mpr
      omega
    · apply decide_eq_decide.mpr
      omega
  have baseZero (l:Fin k)(z:Int)(_lo:H<z)(hi:z≤Bc-2):texEpochLaneGuideRead X.C.D X.C.hPositive (x.tapeB z) l.castSucc=false:=by
    have ll:W0≤z:=(Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))).trans _lo.le
    have ee:0≤Int.ofNat e:=Int.ofNat_le.mpr (Nat.zero_le _)
    have mm:0≤Int.ofNat (4*m):=Int.ofNat_le.mpr (Nat.zero_le _)
    exact stage.zeroCues l z ll (by omega)
  have savedGlyph (l:Fin k)(i:Nat)(hi:i<used l):
      (texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E
        (stationarySlotOld gr (x.tapeB (W0+Int.ofNat (7*m+1)+Int.ofNat i))) l).1=
      vin.data l (texActualSignedWindowColumnMaterial center reverse m (6*m+1+i) l):=by
    have small:i<m:=hi.trans_le (usedCap l)
    have old:=future 0 (by simpa using more) l i small
    simp only [Nat.add_zero,Nat.zero_mul] at old
    have datum:(texEpochIncomingSlotDatum X.C.pPositive X.C.E (before.tapeA (Aj+Int.ofNat i)) l).1=
        vin.data l (texActualSignedWindowColumnMaterial center reverse m (6*m+1+i) l):=by
      rw [ite_eq_left hi] at old
      exact congrArg Prod.fst old
    have outWord:=savedOut l i small
    rw [ite_eq_left hi] at outWord
    exact (congrArg Prod.fst outWord).trans datum
  exact texActualSelectedCompleteFixedMovingFitShiftSuccessAtReachedExteriorMaterial X hk K source coins s jSlot positive Kroom live A1 Bp
    used head center reverse vin vout childCursor semanticRows actual ordinal coin cursor latch ownsA ownsB writesA writesB
    x stage.modeRead stage.poseA stage.poseB usedCap headCap passed ruler marks savedMarks baseLow shortRead baseZero baseRight baseWall baseLeft baseSavedLeft
    oldFit oldChart savedGlyph aRect bRect

end TwoTapes.Physical.Preparation
