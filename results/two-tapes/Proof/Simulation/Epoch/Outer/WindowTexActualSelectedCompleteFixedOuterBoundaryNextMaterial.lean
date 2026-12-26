module
public import WindowTexActualSelectedCompleteFixedOuterBoundaryTypesMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual selected cold 44 paid steps produce exactly the
s=0 packet of the same fixed boundary family. No positive-local
recursive result is needed by this base case. -/
theorem texActualSelectedCompleteFixedOuterBoundaryBaseMaterial {k g : Nat}
    (X : TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (kPos : 0<k)
    (K startupConstant : Nat) (room : 8≤K)
    (ordinary : Int→Fin g) (D0 : Int) (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (totalSource : ∀ i,∃ cmd,source i=some cmd) (coins : CoinTable):
    ∃ packet : texActualSelectedCompleteFixedOuterBoundaryChoiceMaterial X kPos K startupConstant ordinary D0 source coins 0,
      packet.paid=44 :=by
  obtain ⟨cmd,available⟩:=totalSource 0
  exact texActualSelectedCompleteFixedColdBoundaryChoiceMaterial X kPos K startupConstant room ordinary D0
    source coins cmd available

/-- Actual next dyadic epoch from the identical prior attained
packet. The native opener supplies the one real root configuration
and its exact I1 plus independent End/Left charts, including the
actual root writable arenas. Apply the already native strong
induction with exactly its positive-local antecedent at this
epoch, transport the actual receipt to the identical selected
raw P, then perform the actual verified returned-root closing bank.
No alternative opener, child receipt or future boundary is chosen. -/
theorem texActualSelectedCompleteFixedOuterBoundaryNextMaterial {k g : Nat}
    (X : TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (kPos : 0<k)
    (K startupConstant : Nat) (room : 8≤K)
    (ordinary : Int→Fin g) (D0 : Int) (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (totalSource : ∀ i,∃ cmd,source i=some cmd) (coins : CoinTable) (s : Nat)
    (positive : TexActualSelectedCompleteFixedPositiveLocalEpochMaterial X kPos K startupConstant (s+1) D0 source coins)
    (old : texActualSelectedCompleteFixedOuterBoundaryChoiceMaterial X kPos K startupConstant ordinary D0 source coins s):
    Nonempty (texActualSelectedCompleteFixedOuterBoundaryChoiceMaterial X kPos K startupConstant ordinary D0 source coins (s+1)):=by
  let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
  let q:=0+texActualR6CoreExtraMaterial W
  let a:=TexActualEpochBaseAMaterial X.C.perm X.C.guides
  let A:=2*TexSelectedAllocatorFullA X.C.p a
  let B:=TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p (UnitRulerB X.base)
  let T:=texActualSelectedCompleteFixedEpochBanksChoiceMaterial X
  let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.D X.C.E X.last
  let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    X.basePositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.E
  let extra:=texActualEpochGlobalExtraMaterial pos.count close.count
  let c : Configuration 12 A B:=
    ⟨0,(fun z=>texActualEpochRootProductOrdinaryInputWordMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.C.EP X.C.EG X.coldA X.blank (ordinary z)),(fun _=>X.coldB),0,D0⟩
  let DO:=texActualEpochNamedBankMaterial q T 0
  let seed : Configuration (q+extra+1) A B:=
    ⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DO c.state),c.tapeA,c.tapeB,c.headA,c.headB⟩
  let initial : TexActualVirtualRecordMaterial k g:=⟨fun j z=>if j.val=0 then ordinary z else X.blank,fun _=>0⟩
  let start:=texActualNonrootPhysicalWrap (u:=10*B^5+1) seed (0:Fin 1) 0 0 0
    (none : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
  let core:=texActualSelectedCompleteFixedCoreChoiceMaterial X kPos K
  let peek:=texActualR6PeekModeMaterial 0 W
  let rootEntry:=texActualR6PreparedModeMaterial 0 W
  let zero:=texActualR6ZeroModeMaterial 0 W
  let producer:=texActualR6CoreModeMaterial 0 W 0
    (texActualR6StartupSentinelProducerLocalMaterial W (texActualSelectedCompleteFixedAllocatorStopChoiceMaterial k K))
  let live:=texActualR6CoreModeMaterial 0 W 0 (texActualR6StartupSentinelHomeLocalMaterial W 0)
  let done:=texActualR6CoreModeMaterial 0 W 0 (texActualR6StartupSentinelHomeLocalMaterial W 1)
  let returned:=texActualR6ReturnedModeMaterial 0 W
  let home:=texActualSelectedStartupHomeMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
  let low:=texActualSelectedStartupSlotLowMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
  have stat:=texActualSelectedCompleteFixedCoreStaticMaterial X kPos K
  obtain ⟨opened⟩:=texActualSelectedEnlargedOuterNextPositiveEnrichedOpenedPacketMaterial
    X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.basePositive
    X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.D X.C.E X.last
    s K startupConstant D0 kPos source totalSource coins X.blank X.coldB X.B.hinner
    core peek rootEntry zero producer live done returned home low stat.1 stat.2.1 start initial old
  let arena:=texActualOuterEpochArenaRadiusMaterial k K
  let ownsA:=TexActualOuterEpochArenaWithinMaterial 0 arena (2^(s+1))
  let ownsB:=TexActualOuterEpochArenaWithinMaterial D0 arena (2^(s+1))
  let price:=texOriginalActualFixedGlobalPrice k K (k+10) startupConstant
  have enough : 13≤price:=(texOriginalActualFixedGlobalPriceCoversBills k K (k+10) startupConstant).1
  have receipt:=texActualSelectedCompleteFixedRecursiveI4FromPositiveLocalMaterial X kPos room source coins (epochTotal (s+1))
    price enough ownsA ownsB ownsA ownsB positive (s+1) 0 0 (D0-Int.ofNat (s+1)) opened.finish old.logical
    old.virt old.ordinal old.coin old.cursor old.latch opened.frame opened.endChart opened.leftChart
  rw [texActualSelectedCompleteFixedDecodedProgramChoiceEqMaterial X kPos K] at receipt
  let P:=texActualSelectedCompleteFixedProgramChoiceMaterial X kPos K
  let S:=texActualSelectedCompleteFixedSentinelChoiceMaterial X kPos K
  let gr:=texEpochRecordGuidePos X.C.hPositive
  let DG:=texActualEpochNamedBankMaterial q T 4
  let zeroMode:=texActualEpochSentinelOldModeMaterial pos.count close.count zero
  let entryMode:=texActualEpochSentinelOldModeMaterial pos.count close.count rootEntry
  let returnedMode:=texActualEpochSentinelOldModeMaterial pos.count close.count returned
  let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase (UnitRulerB X.base))))) X.A.ha X.B.hinner
    (fun _=>false) (fun _=>false) (fun _=>false)
  let baseCodec:=texPreparedBankCountCodec X.A.hA X.C.pPositive X.B.hB X.C.pPositive X.B.hd X.B.hr raw
  let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec baseCodec X.C.hPositive)
  let V:=texNestedChildRecordView X.C.pPositive (⟨fun d l=>(X.C.E d l).1,fun d l=>(X.C.E d l).2⟩ : TexStationaryRecordView X.C.p k g)
  let read:=fun w j=>V.symbol (U.keepB w) j
  let marked:=fun w j=>V.marked (U.keepB w) j
  let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead X.A.ha X.A.hA X.C.pPositive (stationarySlotOld (by decide : 0<2) w)))
  let token:=fun w=>U.token (U.keepB w)
  let first:=fun w=>U.first (U.keepB w)
  let lastBit:=fun w=>U.last (U.keepB w)
  let readA:=texActualRootSelectedPermanentReadMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.C.EP
  let guideA:=texActualRootSelectedGuideReadMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.C.EG
  let master:=texActualRootEpochMasterBReadMaterial X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr X.C.hPositive
  let bToken:=texActualSharedUnitTokenMaterial X.B.hr gr
  let bFirst:=fun w=>rulerLowBit (texHeaderFlags X.B.hd (unitRulerOld X.B.hr (stationarySlotOld gr w)))
  let bLast:=fun w=>rulerHighBit (texHeaderFlags X.B.hd (unitRulerOld X.B.hr (stationarySlotOld gr w)))
  let recordLeft : Fin B→Bool:=texEpochRecordLeftRead X.C.hPositive
  let readEnd:=texActualEpochRootRecordEndReadMaterial X.B.hd X.B.hh X.B.hr X.C.hPositive
  let column:=texActualSharedUnitLaneMaterial X.C.pPositive X.B.hd X.B.hh X.B.hr gr X.C.E
  let Bp:=D0-Int.ofNat (s+1)
  have acquired:=texActualRootPositiveReceiptReturnedChartPacketMaterial
    X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive
    X.C.EP X.C.EG X.C.E raw P source coins returnedMode (epochTotal (s+1)) price (s+1) K (k+10+15)
    Bp opened.finish old.logical old.virt old.ordinal old.coin old.cursor old.latch ownsA ownsB (Nat.zero_lt_succ s) kPos
    opened.permanent opened.guide opened.master opened.endChart opened.header receipt
  obtain ⟨ret⟩:=acquired
  have date : old.cursor=epochTotal (s+1):=old.measured.finishCursor
  have inputs:=texActualRootPositiveReturnedPacketClosingInputsMaterial P source coins returnedMode read marked
    (epochTotal (s+1)) price (s+1) K (k+10+15) (Nat.zero_lt_succ s) Bp D0 rfl opened.finish opened.headB
    old.logical old.virt old.ordinal old.coin old.cursor old.latch date ownsA ownsB
    readA guideA (fun w=>rulerLowBit (unitRulerBits (master w))) (fun w=>rulerHighBit (unitRulerBits (master w)))
    bToken bFirst bLast recordLeft readEnd column (texActualLaneGuideCallerCode gr) opened.callerCode ret
  have actualExit:=inputs.2.2.2.2.2.2.2.2
  let reports:=Classical.choose actualExit
  have virtual:=(Classical.choose_spec actualExit).1
  have closedChoice:=texActualSelectedEnlargedPositiveClosingPacketMaterial
    X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.basePositive
    X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.D X.C.E X.last
    (s+1) K D0 (Nat.zero_lt_succ s) kPos source coins old.logical ret.output reports ret.virt ret.ord ret.co ret.cur
    (epochTotal (s+1)) ret.lat virtual X.blank X.coldB X.B.hinner
    core returned peek rootEntry zero producer live done home low stat.2.2.2.1 (Ne.symm stat.2.2.1) stat.2.2.2.2.1
    stat.2.2.2.2.2.1 stat.2.2.2.2.2.2.1 stat.1 stat.2.1 stat.2.2.2.2.2.2.2
    ret.finish ret.mode ret.headA inputs.1 inputs.2.1 inputs.2.2.1 old.closed.nextLo old.closed.nextHi ret.permanent
    inputs.2.2.2.1 ret.guide inputs.2.2.2.2.2.1 inputs.2.2.2.2.2.2.1 inputs.2.2.2.2.2.2.2.1 inputs.2.2.2.2.1
  obtain ⟨closed⟩:=closedChoice
  exact texActualOuterPositiveBoundaryFromThreePacketsMaterial S P source coins arena s K (k+10+15)
    startupConstant (fun i=>if i=0 then 0 else D0) D0 start initial (fun _=>rfl)
    (Fin.castSucc (texActualEpochStaticBankModeMaterial DG DG.entry)) zeroMode entryMode returnedMode high token first lastBit U V read marked
    readA guideA (fun w=>rulerLowBit (unitRulerBits (master w))) (fun w=>rulerHighBit (unitRulerBits (master w)))
    bToken bFirst bLast recordLeft readEnd (texActualLaneGuideCallerCode gr) column old opened ret closed

end TwoTapes.Physical.Preparation
