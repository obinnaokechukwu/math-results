module
public import WindowTexActualSelectedCompleteFixedMovingFitShiftFromReturnedActualChartsMaterial
public import WindowTexActualMovingShiftedPhysicalPacketCompactMaterial
public import WindowTexActualPhaseSpliceViewPhysicalEqualityMaterial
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
theorem texActualSelectedCompleteFixedMovingShiftedPacketFromReturnedChartsMaterialCompact {k g:Nat}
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
    let _Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let _wrap (z:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) z (0:Fin 1) ordinal coin cursor latch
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
    let _L:=texOriginalActualAllSuccessfulShiftTable hk X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E slotLow high parentRight hiB loB
    let modeF:=fun i:Fin (texActualDetectorAllFitCount k)=>lift (texActualR6MovingFitModeMaterial 0 W rfl i)
    let _outputF:=fun i:Fin (texActualDetectorAllFitCount k)=>lift (texActualR6MovingFitOutputMaterial 0 W rfl rfl rfl i)
    let _modeS:=fun i:Fin (texOriginalActualAllSuccessfulShiftCount k)=>lift (texActualR6MovingShiftModeMaterial 0 W rfl i)
    let _outputS:=fun i:Fin (texOriginalActualAllSuccessfulShiftCount k)=>lift (texActualR6MovingShiftOutputMaterial 0 W rfl rfl i)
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
    TexActualDetectorFitPrefixChart X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E Aj W0 m used head base k tested →
    (∀ z,Bp≤z → z≤Bc-2 → parentRight (x.tapeB z)=decide (z=Bp)) →
    ∃ packet:TexActualMovingShiftedPhysicalPacketCompactMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E
      (lift (texActualR6MovingSuccessEntryMaterial 0 W rfl))
      Aj W0 Bc B0 ALo Bp m u e jSlot K center reverse used vout x,
      TexActualMovingShiftedQuietCutMaterial S P source coins ordinal coin cursor latch (0:Fin 1) ownsA ownsB
        Aj W0 m K packet.fitPaid packet.shiftPaid x packet.out ∧
      packet.fitPaid=fitPaid ∧ packet.shiftPaid=texActualLaneClockMaterial
        (fun l:Fin k=>texOriginalActualSuccessfulShiftLanePaid W0 Bc m (used l)) k :=by
  intro a b A BSize W pos close Q S P Work wrap lift zero returned gr low high slotLow parentRight loB hiB F L modeF outputF modeS outputS
    LSize m Aj W0 H Bc u e B0 ALo initial before resumed x returnPaid base stage more future usedCap headCap passed marks savedOut
    baseRight baseWall baseLeft baseSavedLeft oldFit oldChart aRect bRect fitCost fitPaid FRun d tested fitChart rawHome
  have actualShift:=texActualSelectedCompleteFixedMovingFitShiftFromReturnedActualChartsMaterial X hk K source coins s jSlot positive Kroom live A1 Bp
    used head center reverse vin vout childCursor semanticRows actual ordinal coin cursor latch ownsA ownsB writesA writesB
    before resumed x returnPaid stage more future usedCap headCap passed marks savedOut baseRight baseWall baseLeft baseSavedLeft oldFit oldChart aRect bRect
  let z:=phaseSpliceView (0:Fin 73) tested
  let shiftCost:=fun l:Fin k=>texOriginalActualSuccessfulShiftLanePaid W0 Bc m (used l)
  let shiftPaid:=texActualLaneClockMaterial shiftCost k
  let LRun:=run L (texActualFixedLanePrefixSeedMaterial z (k-1))
  let y:=LRun shiftPaid
  let finish:=phaseSpliceView (0:Fin 73) y
  let out:=run S x (fitPaid+shiftPaid)
  obtain ⟨_fitReplay,_shiftReplay,state,tapeA,tapeB,headA,headB,work,visits,fitBill,shiftBill,shiftChart,nextChart,emitted,valid,aRectAll,aExterior,bExterior⟩:=actualShift
  have shiftView:phaseSpliceView (0:Fin 73) out=finish:=texActualPhaseSpliceViewPhysicalEqualityMaterial out finish 0 shiftChart.mode tapeA tapeB headA headB
  have chart:TexOriginalActualShiftPrefixChart X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.hPositive X.A.hA X.C.D X.C.E
      Aj W0 m used z k (phaseSpliceView (0:Fin 73) out):=by rw [shiftView]; exact shiftChart
  have grants:=texActualEnlargedMovingReturnGrantsMaterial s k K jSlot positive Kroom live A1 Bp ownsA ownsB writesA writesB aRect bRect
  have corridor:=texActualMovingSuccessCorridorCoordinatesMaterial k m u W0 grants.1 grants.2.2.1 grants.2.2.2.1
  have raw:=texActualMovingSuccessfulShiftRawInletCustodyMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
    X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank
    (modeF initial) Aj W0 Bc B0 ALo m u e jSlot K returnPaid center reverse used head vout before resumed x out tested
    stage fitChart chart grants.1 corridor.2.1 corridor.2.2.1 corridor.2.2.2.2.2.1
  have shortA(i:Nat)(_hi:i<m):
      texActualDetectorFixedShortRead X.C.pPositive X.A.ha X.A.hA (out.tapeA (Aj+Int.ofNat i))=
      texActualDetectorFixedShortRead X.C.pPositive X.A.ha X.A.hA (x.tapeA (Aj+Int.ofNat i)):=by
    have h:=chart.rawA (Aj+Int.ofNat i)
    have h1:texActualDetectorFixedShortRead X.C.pPositive X.A.ha X.A.hA (out.tapeA (Aj+Int.ofNat i))=
        texActualDetectorFixedShortRead X.C.pPositive X.A.ha X.A.hA (tested.tapeA (Aj+Int.ofNat i)):=by
      unfold texActualDetectorFixedShortRead texFixedSecondARead
      exact congrArg (fun w=>unitRulerBits (unitRulerOld X.A.ha w)) h
    exact h1.trans (texActualMovingStageObserversHeldMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive _ _ (fitChart.keepA _)).1
  have signHeld(l:Fin k):texEpochLaneGuideRead X.C.D X.C.hPositive (out.tapeB (W0+Int.ofNat (8*m+1+l.val))) (Fin.last k)=reverse l:=by
    have lo:H<W0+Int.ofNat (8*m+1+l.val):=Int.add_lt_add_left (Int.ofNat_lt.mpr (by omega)) _
    have hi:W0+Int.ofNat (8*m+1+l.val)<Bc:=by
      have h:=corridor.2.2.2.2.1 l
      change W0+Int.ofNat (8*m+1+l.val)<Bc-2-Int.ofNat (u-1) at h
      have nn:0≤Int.ofNat (u-1):=Int.ofNat_le.mpr (Nat.zero_le _)
      omega
    rw [raw.2.2.2.2.2.2.2.2.2 _ (.inr lo),stage.off _ ⟨hi,.inr lo⟩]
    exact stage.resumeSigns l
  have wallHeld(z:Int)(lo:W0≤z)(hi:z≤W0+Int.ofNat (8*m)):
      texEpochLaneGuideRead X.C.D X.C.hPositive (out.tapeB z) (Fin.last k)=decide (z=H):=
    (chart.wallB z).trans ((fitChart.wallB z).trans (baseWall z lo hi))
  have allLeft(z:Int):texEpochRecordLeftRead X.C.hPositive (out.tapeB z)=texEpochRecordLeftRead X.C.hPositive (x.tapeB z):=
    (chart.leftB z).trans (fitChart.leftB z)
  have homeHeld(z:Int)(lo:Bp≤z)(hi:z≤Bc-2):parentRight (out.tapeB z)=decide (z=Bp):=by
    have rawCtrl:= (chart.rawB z).trans (congrArg (texEpochMirrorRawControl X.C.pPositive X.B.hd X.B.hh X.B.hr) (fitChart.rawB z))
    have fact:=texCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr
      (out.tapeB z) (x.tapeB z) rawCtrl
    exact (congrArg (fun v:Fin 2=>decide (v=(1:Fin 2))) fact.2.2.2).trans (rawHome z lo hi)
  have headerHeld(z:Int)(lo:Bc≤z):out.tapeB z=x.tapeB z:=by
    have h:H<z:=by
      have r:=corridor.2.2.2.2.2.1
      have hh:H≤W0+Int.ofNat (8*m):=Int.add_le_add_left (Int.ofNat_le.mpr (by omega)) _
      exact (hh.trans_lt r).trans_le lo
    exact raw.2.2.2.2.2.2.2.2.2 z (.inr h)
  have window(l:Fin k)(i:Nat)(hi:i≤6*m):let z:=texActualOrientedWindowColumnMaterial (texActualSignedShiftedCenterMaterial center reverse used l) m (reverse l) i
      texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E
        (stationarySlotOld gr (out.tapeB (W0+Int.ofNat i))) l=(vout.data l z,decide (z=vout.head l)):=by
    dsimp only
    rw [tapeB,texActualOrientedWindowColumnMatchesChart]
    have h:=nextChart i hi l
    exact Prod.ext h.1 h.2
  let packet:TexActualMovingShiftedPhysicalPacketCompactMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E
      (lift (texActualR6MovingSuccessEntryMaterial 0 W rfl))
      Aj W0 Bc B0 ALo Bp m u e jSlot K center reverse used vout x:={
    fitPaid:=fitPaid,shiftPaid:=shiftPaid,out:=out,state:=state,poseA:=raw.1,poseB:=raw.2.1
    fitCap:=fitBill,shiftCap:=shiftBill
    window:=window,emitted:=emitted,valid:=valid,nav:=raw.2.2.2.2.2.2.2.2.1,shortA:=shortA
    zeroGuide:=raw.2.2.1,saved:=raw.2.2.2.1,right:=raw.2.2.2.2.1,arith:=raw.2.2.2.2.2.1,index:=raw.2.2.2.2.2.2.1,
    shortB:=raw.2.2.2.2.2.2.2.1,signs:=signHeld,wall:=wallHeld,left:=allLeft,rawHome:=homeHeld,header:=headerHeld
  }
  exact ⟨packet,⟨rfl,work,visits,aRectAll,aExterior,bExterior⟩,rfl,rfl⟩

end TwoTapes.Physical.Preparation
