module
public import WindowTexActualSelectedCompleteFixedMovingDetectorAtReachedExteriorMaterial
public import WindowTexActualDetectorAllFitMeasuredWithWallZeroMaterial
public import WindowTexActualSelectedCompleteFixedMovingDetectorAtReachedMaterial
public import WindowTexActualSelectedCompleteFixedMovingFitShiftSuccessAtReachedExteriorMaterial
public import WindowTexActualSelectedCompleteFixedDecodedProgramChoiceMaterial
public import WindowTexActualSelectedCompleteFixedMovingFitShiftRowsMaterial
public import WindowTexActualMovingFitMountedExactAtReachedMaterial
public import WindowTexActualDetectorAllFitMeasured
public import WindowTexActualEnlargedMovingSaverIncomingGrantsMaterial
public import WindowTexActualMovingSlotRectGrantMaterial
public import WindowTexActualMovingStageObserversMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The once-chosen complete physical program's actual range11 fit and
range12 shift rows. All later measured route choices already reside in
the same literal fixed rest below the bank; no alternative P or
assumed physical execution. -/
theorem texActualSelectedCompleteFixedMovingDetectorAtReachedExteriorWallZeroMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (s jSlot:Nat) (positive:0<s) (Kroom:8≤K) (live:jSlot<2^texShortScale s) (A1 Bp:Int)
    (used head:Fin k→Nat) (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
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
    let _L:=texOriginalActualAllSuccessfulShiftTable hk X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E slotLow high parentRight hiB loB
    let modeF:=fun i:Fin (texActualDetectorAllFitCount k)=>lift (texActualR6MovingFitModeMaterial 0 W rfl i)
    let outputF:=fun i:Fin (texActualDetectorAllFitCount k)=>lift (texActualR6MovingFitOutputMaterial 0 W rfl rfl rfl i)
    let _modeS:=fun i:Fin (texOriginalActualAllSuccessfulShiftCount k)=>lift (texActualR6MovingShiftModeMaterial 0 W rfl i)
    let _outputS:=fun i:Fin (texOriginalActualAllSuccessfulShiftCount k)=>lift (texActualR6MovingShiftOutputMaterial 0 W rfl rfl i)
    let LSize:=2^s
    let m:=2^texShortExponent s
    let Aj:=A1+Int.ofNat (jSlot*(K*m))
    let W0:=Bp+Int.ofNat s+Int.ofNat (4*LSize+1)
    let H:=W0+Int.ofNat (6*m)
    let initial:Fin (texActualDetectorAllFitCount k):=⟨0,Nat.mul_pos (by decide:0<90) (Nat.succ_pos (k-1))⟩
    ∀ x:Configuration Q A BSize,
    let base:=phaseSpliceView (0:Fin 90) x
    let seed:=texActualFixedLanePrefixSeedMaterial base (k-1)
    let cost:=fun l:Fin k=>texOriginalActualFitLanePaid m (used l)
    let paid:=texActualLaneClockMaterial cost k
    let R:=run F seed
    let y:=R paid
    let failed:=texOriginalActualFitPrefixFailed m used head k
    let out:=run S x paid
    x.state=modeF initial → x.headA=Aj → x.headB=H →
    (∀ l,used l≤m) → (∀ l,head l≤6*m) →
    (∀ i<m,let w:=x.tapeA (Aj+Int.ofNat i);low w=decide (i=0)∧high w=decide (i+1=m)) →
    (∀ i≤m+1,texEpochRecordLeftRead X.C.hPositive (x.tapeB (H+Int.ofNat i))=decide (i=m+1)) →
    (∀ l i,i<m→(texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E
      (stationarySlotOld gr (x.tapeB (W0+Int.ofNat (7*m+1)+Int.ofNat i))) l).2=decide (i<used l)) →
    (∀ z,H≤z → z≤W0+Int.ofNat (8*m) → texEpochLaneGuideRead X.C.D X.C.hPositive (x.tapeB z) (Fin.last k)=decide (z=H)) →
    (∀ i≤6*m,texEpochLaneGuideRead X.C.D X.C.hPositive (x.tapeB (W0+Int.ofNat i)) (Fin.last k)=decide (i=6*m)) →
    (∀ i≤6*m,texEpochRecordLeftRead X.C.hPositive (x.tapeB (W0+Int.ofNat i))=decide (i=0)) →
    (∀ l i,i≤6*m→(texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E
      (stationarySlotOld gr (x.tapeB (W0+Int.ofNat i))) l).2=decide (i=head l)) →
    (∀ z,A1≤z → z<A1+Int.ofNat (K*LSize) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*LSize) → ownsB z∧writesB z) →
    (∀ t≤paid,run S x t=texActualMovingRetagCfgMaterial outputF (R t)) ∧
    out.state=(if failed then lift (texActualR6MovingFailEntryMaterial 0 W rfl)
      else lift (texActualR6MovingShiftModeMaterial 0 W rfl (texActualR6MovingShiftLaunchMaterial k))) ∧
    (∀ t≤paid,Work t (wrap x)=some (wrap (run S x t),texTwoTapeOriginalQuietReports (run S x) cursor ordinal 0 t)) ∧
    (∀ t≤paid,ownsA (run S x t).headA∧ownsB (run S x t).headB) ∧
    paid≤k*(40*m) ∧
    (failed=true ↔ ∃ j:Fin k,¬(2*m+used j≤head j∧head j≤4*m+used j)) ∧
    TexActualDetectorFitPrefixChart X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E Aj W0 m used head base k
      (phaseSpliceView (texOriginalActualFitStickyLaunch failed) y) ∧
    (∀ t≤paid,Aj≤(run S x t).headA∧(run S x t).headA<Aj+Int.ofNat m∧W0≤(run S x t).headB) ∧
    (∀ t≤paid,∀ z,z<Aj∨Aj+Int.ofNat m≤z → (run S x t).tapeA z=x.tapeA z) ∧
    (∀ t≤paid,∀ z,z<W0 → (run S x t).tapeB z=x.tapeB z) ∧
    (∀ l:Fin k,texEpochLaneGuideRead X.C.D X.C.hPositive (out.tapeB H) l.castSucc=false) := by
  intro a b A BSize W pos close Q S P Work wrap lift zero returned gr low high slotLow parentRight loB hiB F L modeF outputF modeS outputS
    LSize m Aj W0 H initial x base seed cost paid R y failed out mode atA atB usedCap headCap ruler savedLeft saved wall wallChart left mark aRect bRect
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
  have lowFactors (x y:Fin A)(h:texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y):low x=low y:=
    congrArg rulerLowBit (texActualMovingStageObserversHeldMaterial hN hw ha hA hp x y h).1
  have highFactors (x y:Fin A)(h:texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y):high x=high y:=
    congrArg rulerHighBit (texActualMovingStageObserversHeldMaterial hN hw ha hA hp x y h).1
  obtain ⟨mp,_half,_firstLease,leaseB,_sign,saveFit⟩:=
    texActualEnlargedMovingSaverIncomingGrantsMaterial s k K positive Kroom A1 Bp ownsA ownsB writesA writesB aRect bRect
  have aLease:=texActualMovingSlotRectGrantMaterial s K jSlot Kroom live A1 ownsA writesA aRect
  have bLease (z:Int)(lo:W0≤z)(hi:z≤W0+Int.ofNat (8*m)):ownsB z:=(leaseB z lo (hi.trans saveFit)).1
  have grant (i:Nat)(hi:i≤6*m):writesB (W0+Int.ofNat i):=
    (leaseB _ (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _)))
      ((Int.add_le_add_left (Int.ofNat_le.mpr (show i≤8*m by omega)) W0).trans saveFit)).2
  have actual:=texActualDetectorAllFitMeasuredWithWallZeroMaterial hk hp hd hh hr hg D E low high lowFactors highFactors Aj W0 m used head mp usedCap headCap
    base rfl atA atB ruler savedLeft saved wall wallChart left mark
    (fun z=>ownsA z∧Aj≤z∧z<Aj+Int.ofNat m) (fun z=>ownsB z∧W0≤z) writesA writesB
    (fun i hi=>⟨⟨(aLease i (by omega)).1,Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _)),
      Int.add_lt_add_left (Int.ofNat_lt.mpr hi) _⟩,(aLease i (by omega)).2⟩)
    (fun z lo hi=>⟨bLease z lo hi,lo⟩) grant
  obtain ⟨hit,early,visits,bill,criterion,chart,wallZero⟩:=actual
  have rows:=texActualSelectedCompleteFixedMovingFitShiftRowsMaterial X hk K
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
  have mounted:=texActualMovingFitMountedExactAtReachedMaterial W rfl rfl rfl lift S zero returned F x paid failed launch workHigh unit
    (0:Fin 1) source coins ordinal coin cursor latch ownsA ownsB mode rows.2.2.1 rows.1
    (fun t ht=>⟨(early t ht).2,(early t ht).1⟩) hit (fun t ht=>⟨(visits t ht).1.1,(visits t ht).2.1⟩)
  have physical (t:Nat)(ht:t≤paid):Aj≤(run S x t).headA∧(run S x t).headA<Aj+Int.ofNat m∧W0≤(run S x t).headB:=by
    rw [mounted.1 t ht]
    exact ⟨(visits t ht).1.2.1,(visits t ht).1.2.2,(visits t ht).2.2⟩
  refine ⟨mounted.1,mounted.2.1,mounted.2.2.1,mounted.2.2.2,bill,criterion,chart,physical,?_,?_,?_⟩
  · intro t ht z off
    apply texActualMovingUnscannedAExteriorMaterial S x t z
    intro i hi
    have actual:=physical i (by omega)
    rcases off with lo|upper
    · exact ne_of_lt (lo.trans_le actual.1)
    · exact ne_of_gt (actual.2.1.trans_le upper)
  · intro t ht z lo
    exact texRefinedUnscannedBExteriorMaterial S x t z (fun i hi=>ne_of_lt (lo.trans_le (physical i (by omega)).2.2))

  · intro l
    change texEpochLaneGuideRead D hg ((run S x paid).tapeB H) l.castSucc=false
    rw [mounted.1 paid le_rfl]
    exact wallZero l

end TwoTapes.Physical.Preparation
