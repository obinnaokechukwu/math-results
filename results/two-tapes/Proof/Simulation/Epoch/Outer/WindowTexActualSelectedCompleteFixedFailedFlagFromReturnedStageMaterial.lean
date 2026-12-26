module
public import WindowTexActualSelectedCompleteFixedMovingDetectorFromReturnedStageExteriorWallZeroMaterial
public import WindowTexActualSelectedCompleteFixedMovingFailedFlagFromReachedMaterial
public import WindowTexActualMovingWholeSlotRectGrantMaterial
public import WindowTexActualSelectedCompleteFixedMovingDetectorAtReachedExteriorWallZeroMaterial
public import WindowTexActualSelectedCompleteFixedDecodedProgramChoiceMaterial
public import WindowTexActualMovingCausalPrefixPacketMaterial
public import WindowTexActualMovingReturnedFitPhysicalCustodyMaterial
public import WindowTexActualMovingReturnedFitIndicesMaterial
public import WindowTexActualSelectedCompleteFixedMovingDetectorAtReachedMaterial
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
theorem texActualSelectedCompleteFixedFailedFlagFromReturnedStageMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (s jSlot:Nat) (positive:0<s) (Kroom:8≤K) (live:jSlot<2^texShortScale s) (A1 Bp:Int)
    (used:Fin k → Nat) (center:Fin k → Int) (reverse:Fin k → Bool)
    (vin vout:TexActualVirtualRecordMaterial k g) (childCursor:Nat) (semanticRows:List (Fin k → Fin g))
    (actual:texActualVirtualRun source (2^texShortExponent s) childCursor vin=some (vout,semanticRows))
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB:Int → Prop):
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
    let _slotLow:=fun w:Fin A=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive w))
    let parentRight:=fun w:Fin BSize=>decide (texRefinedActualFullBpRead X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr w=(1:Fin 2))
    let _loB:=fun w:Fin BSize=>rulerLowBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld gr w)))
    let _hiB:=fun w:Fin BSize=>rulerHighBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld gr w)))
    let _F:=texActualR6MovingFitBankMaterial hk X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E low high
    let _L:=texOriginalActualAllSuccessfulShiftTable hk X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E _slotLow high parentRight _hiB _loB
    let modeF:=fun i:Fin (texActualDetectorAllFitCount k)=>lift (texActualR6MovingFitModeMaterial 0 W rfl i)
    let _outputF:=fun i:Fin (texActualDetectorAllFitCount k)=>lift (texActualR6MovingFitOutputMaterial 0 W rfl rfl rfl i)
    let _modeS:=fun i:Fin (texOriginalActualAllSuccessfulShiftCount k)=>lift (texActualR6MovingShiftModeMaterial 0 W rfl i)
    let _outputS:=fun i:Fin (texOriginalActualAllSuccessfulShiftCount k)=>lift (texActualR6MovingShiftOutputMaterial 0 W rfl rfl i)
    let LSize:=2^s
    let m:=2^texShortExponent s
    let Aj:=A1+Int.ofNat (jSlot*(K*m))
    let W0:=Bp+Int.ofNat s+Int.ofNat (4*LSize+1)
    let H:=W0+Int.ofNat (6*m)
    let initial:Fin (texActualDetectorAllFitCount k):=⟨0,Nat.mul_pos (by decide:0<90) (Nat.succ_pos (k-1))⟩
    let Bc:=W0+Int.ofNat ((k+10+2)*m)
    let B0:=W0+Int.ofNat (((k+10+1)*m)-1)
    let u:=texShortScale s
    let e:=texShortExponent s
    let ALo:=Bc-2-Int.ofNat (u-1)
    ∀ (before resumed x:Configuration Q A BSize)(returnPaid:Nat),
    TexActualMovingReturnedPhysicalStageMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank
      (modeF initial) true Aj W0 Bc B0 ALo m u e jSlot K returnPaid center reverse used vout before resumed x →
    (∀ l,used l≤m) →
    (∀ l,center l-Int.ofNat m≤vin.head l∧vin.head l≤center l+Int.ofNat m) →
    (∀ z,A1≤z → z<A1+Int.ofNat (K*LSize) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*LSize) → ownsB z∧writesB z) →
    (∃ l:Fin k,¬(texActualSignedShiftedCenterMaterial center reverse used l-Int.ofNat m≤vout.head l∧
      vout.head l≤texActualSignedShiftedCenterMaterial center reverse used l+Int.ofNat m)) →
    let cost:=fun l:Fin k=>texOriginalActualFitLanePaid m (used l)
    let fitPaid:=texActualLaneClockMaterial cost k
    let tested:=run S x fitPaid
    let flag:=run S tested (m+4)
    fitPaid≤k*(40*m) ∧
    tested.state=lift (texActualR6MovingFailEntryMaterial 0 W rfl) ∧
    flag.state=lift (texActualR6MovingPostCountdownEntryMaterial 0 W rfl) ∧ flag.headA=Aj ∧ flag.headB=W0+Int.ofNat (7*m+1) ∧
    (∀ z,texEpochIncomingSlotProtected X.C.pPositive (tested.tapeA z)=texEpochIncomingSlotProtected X.C.pPositive (x.tapeA z)) ∧
    (∀ z,z<Aj∨Aj+Int.ofNat (K*m)≤z → tested.tapeA z=x.tapeA z) ∧
    (∀ z,stationarySlotOld gr (tested.tapeB z)=stationarySlotOld gr (x.tapeB z)) ∧
    (∀ z,texEpochRecordLeftRead X.C.hPositive (tested.tapeB z)=texEpochRecordLeftRead X.C.hPositive (x.tapeB z)) ∧
    (∀ z,texEpochLaneGuideRead X.C.D X.C.hPositive (tested.tapeB z) (Fin.last k)=texEpochLaneGuideRead X.C.D X.C.hPositive (x.tapeB z) (Fin.last k)) ∧
    (∀ z,z<W0∨H<z → tested.tapeB z=x.tapeB z) ∧
    (∀ l:Fin k,texEpochLaneGuideRead X.C.D X.C.hPositive (tested.tapeB H) l.castSucc=false) ∧
    texEpochRecordLeftRead X.C.hPositive (flag.tapeB (W0+Int.ofNat (7*m+1)))=false ∧
    stationarySlotPayload (by decide:0<2) (flag.tapeA Aj)=1 ∧
    (∀ z,stationarySlotOld (by decide:0<2) (flag.tapeA z)=stationarySlotOld (by decide:0<2) (tested.tapeA z)) ∧
    (∀ z,z≠Aj → flag.tapeA z=tested.tapeA z) ∧
    (∀ z,z≠W0+Int.ofNat (7*m+1) → flag.tapeB z=tested.tapeB z) ∧
    (∀ z l,texEpochLaneGuideRead X.C.D X.C.hPositive (flag.tapeB z) l=texEpochLaneGuideRead X.C.D X.C.hPositive (tested.tapeB z) l) ∧
    (∀ z,stationarySlotOld gr (flag.tapeB z)=stationarySlotOld gr (tested.tapeB z)) ∧
    (∀ t≤fitPaid,Work t (wrap x)=some (wrap (run S x t),texTwoTapeOriginalQuietReports (run S x) cursor ordinal 0 t)) ∧
    (∀ t≤fitPaid,ownsA (run S x t).headA∧ownsB (run S x t).headB) ∧
    (∀ t≤m+4,Work t (wrap tested)=some (wrap (run S tested t),texTwoTapeOriginalQuietReports (run S tested) cursor ordinal 0 t)) ∧
    (∀ t≤m+4,ownsA (run S tested t).headA∧ownsB (run S tested t).headB) := by
  intro a b A BSize W pos close Q S P Work wrap lift zero returned gr low high slotLow parentRight loB hiB F L modeF outputF modeS outputS
    LSize m Aj W0 H initial Bc B0 u e ALo before resumed x returnPaid stage usedCap oldFit aRect bRect failedVirtual cost fitPaid tested flag
  obtain ⟨head,_headCap,_marks,criterion,_signed,_savedOut,_right,_wholeLeft,_wall,savedLeft,replay,testMode,fitWork,fitVisits,fitCap,bad,chart,_fitHeads,fitExteriorA,_fitExteriorB,wallZero⟩:=
    texActualSelectedCompleteFixedMovingDetectorFromReturnedStageExteriorWallZeroMaterial X hk K source coins s jSlot positive Kroom live A1 Bp used center reverse vin vout childCursor semanticRows actual ordinal coin cursor latch
      ownsA ownsB writesA writesB before resumed x returnPaid stage usedCap oldFit aRect bRect
  let base:=phaseSpliceView (0:Fin 90) x
  let seed:=texActualFixedLanePrefixSeedMaterial base (k-1)
  let y:=run F seed fitPaid
  let failed:=texOriginalActualFitPrefixFailed m used head k
  have failedNow:failed=true:=by
    apply bad.mpr
    obtain ⟨l,wrong⟩:=failedVirtual
    exact ⟨l,fun ok=>wrong ((criterion l).mp ok)⟩
  have fitMode:tested.state=lift (texActualR6MovingFailEntryMaterial 0 W rfl):=by
    change tested.state=(if failed then _ else _) at testMode
    rw [failedNow] at testMode
    exact testMode
  have physical:tested=texActualMovingRetagCfgMaterial outputF y:=replay fitPaid le_rfl
  have poseA:tested.headA=Aj:=by rw [physical]; exact chart.a
  have poseB:tested.headB=H:=by rw [physical]; exact chart.b
  have fittedSaved:∀ i≤m+1,texEpochRecordLeftRead X.C.hPositive (tested.tapeB (tested.headB+Int.ofNat i))=decide (i=m+1):=by
    intro i hi
    rw [poseB,physical]
    exact (chart.leftB (H+Int.ofNat i)).trans (savedLeft i hi)
  have grantA:ownsA Aj∧writesA Aj:=by
    have grant:=texActualMovingWholeSlotRectGrantMaterial s K jSlot live A1 ownsA writesA aRect 0 (Nat.mul_pos (by omega) (Nat.two_pow_pos _))
    change ownsA (Aj+0)∧writesA (Aj+0) at grant
    rw [Int.add_zero] at grant
    exact grant
  obtain ⟨mp,_half,_,grantB,_signRoom,savedRoom⟩:=texActualEnlargedMovingSaverIncomingGrantsMaterial s k K positive Kroom A1 Bp ownsA ownsB writesA writesB aRect bRect
  have savedBound:∀ i≤m+1,H+Int.ofNat i≤Bc-1:=by
    intro i hi
    have b:6*m+i≤8*m:=by omega
    have cast:Int.ofNat (6*m+i)≤Int.ofNat (8*m):=Int.ofNat_le.mpr b
    change W0+Int.ofNat (8*m)≤Bc-1 at savedRoom
    change W0+Int.ofNat (6*m)+Int.ofNat i≤Bc-1
    have addr:W0+Int.ofNat (6*m)+Int.ofNat i=W0+Int.ofNat (6*m+i):=by
      rw [Int.add_assoc]
      exact congrArg (fun z:Int=>W0+z) (Int.ofNat_add_ofNat _ _)
    rw [addr]
    exact (Int.add_le_add_left cast _).trans savedRoom
  have lease:∀ i≤m+1,ownsB (tested.headB+Int.ofNat i):=by
    intro i hi
    rw [poseB]
    have hW:W0≤H:=Int.le_add_of_nonneg_right (Int.natCast_nonneg _)
    have hi0:H≤H+Int.ofNat i:=Int.le_add_of_nonneg_right (Int.natCast_nonneg _)
    exact (grantB _ (hW.trans hi0) (savedBound i hi)).1
  have savedWrite:writesB (W0+Int.ofNat (7*m+1)):=by
    have eq:H+Int.ofNat (m+1)=W0+Int.ofNat (7*m+1):=by
      dsimp only [H]
      rw [Int.add_assoc]
      calc
        _=W0+Int.ofNat (6*m+(m+1)):=congrArg (fun z:Int=>W0+z) (Int.ofNat_add_ofNat _ _)
        _=_:=congrArg (fun t:Nat=>W0+Int.ofNat t) (by omega)
    rw [←eq]
    have hW:W0≤H:=Int.le_add_of_nonneg_right (Int.natCast_nonneg _)
    have h0:H≤H+Int.ofNat (m+1):=Int.le_add_of_nonneg_right (Int.natCast_nonneg _)
    exact (grantB _ (hW.trans h0) (savedBound (m+1) le_rfl)).2
  obtain ⟨modeFlag,atA,atB,clear,bit,oldA,offA,offB,guideB,oldB,flagWork,flagVisits⟩:=
    texActualSelectedCompleteFixedMovingFailedFlagFromReachedMaterial X hk K source coins (0:Fin 1) ordinal coin cursor latch ownsA ownsB writesA writesB
      tested Aj W0 m mp fitMode poseA poseB fittedSaved grantA lease savedWrite
  refine ⟨fitCap,fitMode,modeFlag,atA,atB,?_,?_,?_,?_,?_,?_,wallZero,clear,bit,oldA,offA,offB,guideB,oldB,fitWork,fitVisits,flagWork,flagVisits⟩
  · intro z; rw [physical]; exact chart.keepA z
  · intro z off
    apply fitExteriorA fitPaid le_rfl z
    rcases off with lo|hi
    · exact Or.inl lo
    · right
      have bound:m≤K*m:=by
        calc m=1*m:=by simp
             _≤K*m:=Nat.mul_le_mul_right _ (by omega)
      exact (Int.add_le_add_left (Int.ofNat_le.mpr bound) Aj).trans hi
  · intro z; rw [physical]; exact chart.rawB z
  · intro z; rw [physical]; exact chart.leftB z
  · intro z; rw [physical]; exact chart.wallB z
  · intro z off; rw [physical]; exact chart.outsideB z off

end TwoTapes.Physical.Preparation
