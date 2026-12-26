module
public import WindowTexActualSelectedCompleteFixedMovingFitShiftSuccessAtReachedExteriorMaterial
public import WindowTexActualSelectedCompleteFixedMovingDetectorFromReturnedStageMaterial
public import WindowTexActualMovingSuccessCorridorCoordinatesMaterial
public import WindowTexActualMovingFutureIncomingAfterMeasuredSuccessMaterial
public import WindowTexActualEnlargedMovingReturnGrantsMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualSelectedCompleteFixedMovingFitShiftFromReturnedActualChartsMaterial
public import WindowTexActualMovingFitReplayPrefixCustodyMaterial
public import WindowTexActualMovingSuccessfulShiftARowCustodyMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The actual return supplies the physical ruler/cue inputs to the
real successful measured fit and all-lane shift. The detector's
actual chosen head/marks and saved glyphs are used at this same
returned configuration; no future physical chart is assumed. -/
theorem texActualSelectedCompleteFixedMovingFitShiftObservedPrefixMaterial {k g:Nat}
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
    let L:=texOriginalActualAllSuccessfulShiftTable hk X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E slotLow high parentRight hiB loB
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
    let z:=phaseSpliceView (0:Fin 73) tested
    let shiftCost:=fun l:Fin k=>texOriginalActualSuccessfulShiftLanePaid W0 Bc m (used l)
    let shiftPaid:=texActualLaneClockMaterial shiftCost k
    let LRun:=run L (texActualFixedLanePrefixSeedMaterial z (k-1))
    let y:=LRun shiftPaid
    let _finish:=phaseSpliceView (0:Fin 73) y
    let _out:=run S x (fitPaid+shiftPaid)
    let nav:=texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    let returned:=lift (texActualR6ReturnedModeMaterial 0 W)
    ∀ t≤fitPaid+shiftPaid,
      (∀ z,nav ((run S x t).tapeA z)=nav (x.tapeA z)) ∧
      (∀ z,z<W0 → (run S x t).tapeB z=x.tapeB z) ∧
      (run S x t).state≠returned :=by
  intro a b A BSize W pos close Q S P Work wrap lift zero oldReturned gr low high slotLow parentRight loB hiB F L modeF outputF modeS outputS
    LSize m Aj W0 H Bc u e B0 ALo initial before resumed x returnPaid base stage more future usedCap headCap passed marks savedOut
    baseRight baseWall baseLeft baseSavedLeft oldFit oldChart aRect bRect fitCost fitPaid FRun d tested z shiftCost shiftPaid LRun y finish out nav returned
  have measured:=texActualSelectedCompleteFixedMovingFitShiftFromReturnedActualChartsMaterial X hk K source coins s jSlot positive Kroom live A1 Bp
    used head center reverse vin vout childCursor semanticRows actual ordinal coin cursor latch ownsA ownsB writesA writesB
    before resumed x returnPaid stage more future usedCap headCap passed marks savedOut baseRight baseWall baseLeft baseSavedLeft oldFit oldChart aRect bRect
  obtain ⟨fitReplay,shiftReplay,_state,_tapeA,_tapeB,_headA,_headB,_work,_visits,_fitBill,_shiftBill,_shiftChart,_nextChart,_emitted,_valid,_aRectAll,_aExterior,bExterior⟩:=measured
  have inj:=texActualEpochSentinelOldModeInjectiveMaterial (q:=0+texActualR6CoreExtraMaterial W) pos.count close.count
  have fitHeld:=texActualMovingFitReplayPrefixCustodyMaterial hk X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E
    low high W rfl rfl rfl lift inj S x fitPaid fitReplay
  have fitNav(t:Nat)(ht:t≤fitPaid)(w:Int):
      nav ((run S x t).tapeA w)=nav (x.tapeA w):=
    (texActualMovingStageObserversHeldMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive _ _ ((fitHeld t ht).2.1 w)).2.1
  have shiftRows:=texActualMovingAllSuccessfulShiftARowCustodyMaterial hk X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E slotLow high parentRight hiB loB
  have shiftNav:=texActualARowObserverRunMaterial L nav shiftRows (texActualFixedLanePrefixSeedMaterial z (k-1))
  have seedA(n:Nat): (texActualFixedLanePrefixSeedMaterial z n).tapeA=z.tapeA:=by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  have seam(w:Int):nav ((texActualFixedLanePrefixSeedMaterial z (k-1)).tapeA w)=nav ((run S x fitPaid).tapeA w):=by
    rw [seedA,fitReplay fitPaid le_rfl]
    rfl
  have shiftProper(i:Fin (texOriginalActualAllSuccessfulShiftCount k)):
      outputS i≠returned:=by
    intro eq
    have bad:=inj eq
    unfold outputS texActualR6MovingShiftOutputMaterial at bad
    split at bad
    · unfold texActualR6MovingSuccessEntryMaterial at bad
      exact (texActualR6CorePhysicalBankOutsideDispatchMaterial 0 W 13 (by decide) _).2.1 bad
    · unfold texActualR6MovingShiftModeMaterial at bad
      exact (texActualR6CorePhysicalBankOutsideDispatchMaterial 0 W 12 (by decide) _).2.1 bad
  intro t ht
  refine ⟨?_,bExterior t ht,?_⟩
  · intro w
    by_cases prior:t≤fitPaid
    · exact fitNav t prior w
    · let r:=t-fitPaid
      have date:fitPaid+r=t:=by dsimp only [r]; omega
      have rb:r≤shiftPaid:=by dsimp only [r]; omega
      rw [←date,shiftReplay r rb]
      exact (shiftNav r w).trans ((seam w).trans (fitNav fitPaid le_rfl w))
  · by_cases prior:t≤fitPaid
    · exact (fitHeld t prior).1
    · let r:=t-fitPaid
      have date:fitPaid+r=t:=by dsimp only [r]; omega
      have rb:r≤shiftPaid:=by dsimp only [r]; omega
      rw [←date,shiftReplay r rb]
      exact shiftProper _

end TwoTapes.Physical.Preparation
