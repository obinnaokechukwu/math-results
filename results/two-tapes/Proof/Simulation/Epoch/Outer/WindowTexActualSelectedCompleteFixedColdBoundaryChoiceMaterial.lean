module
public import WindowTexActualSelectedCompleteFixedProgramChoiceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual cold44 outer first boundary specialized to the
one chosen complete enlarged static core and actual epoch banks.
The genuine unit13 receipt and original first command remain
the same already-measured native construction. This supplies
the true base case for the chosen fixed program, without any
future root-service premise. The explicit dependent proposition is exactly the native packet
with these fixed arguments and the once-selected named P. -/
theorem texActualSelectedCompleteFixedColdBoundaryChoiceMaterial {k g : Nat}
    (X : TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (kPos : 0<k)
    (K startupConstant : Nat) (room : 8≤K)
    (ordinary : Int→Fin g) (Bparent : Int)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (cmd : OriginalPaperParallelAction k (Fin g)) (available0 : source 0=some cmd) :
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
      ⟨0,(fun z=>texActualEpochRootProductOrdinaryInputWordMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.C.EP X.C.EG X.coldA X.blank (ordinary z)),
        (fun _=>X.coldB),0,Bparent⟩
    let DO:=texActualEpochNamedBankMaterial q T 0
    let seed : Configuration (q+extra+1) A B:=
      ⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DO c.state),c.tapeA,c.tapeB,c.headA,c.headB⟩
    let logical : TexActualVirtualRecordMaterial k g:=⟨fun j z=>if j.val=0 then ordinary z else X.blank,fun _=>0⟩
    let readA:=texActualRootSelectedPermanentReadMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.C.EP
    let master:=texActualRootEpochMasterBReadMaterial X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr X.C.hPositive
    let gr:=texEpochRecordGuidePos X.C.hPositive
    let P:=texActualSelectedCompleteFixedProgramChoiceMaterial X kPos K
    let wrap (x : Configuration (q+extra+1) A B):=texActualNonrootPhysicalWrap (u:=10*B^5+1) x (0:Fin 1) 0 0 0
      (none : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    let DG:=texActualEpochNamedBankMaterial q T 4
    let arena:=texActualOuterEpochArenaRadiusMaterial k K
    let origin : Fin 2→Int:=fun i=>if i=0 then 0 else Bparent
    let price:=texOriginalActualFixedGlobalPrice k K (k+10) startupConstant
    let Packet:=TexActualOuterMeasuredClosedBoundaryPacketMaterial P source coins price arena 0 origin (wrap seed) logical readA
      (fun w=>rulerLowBit (unitRulerBits (master w))) (fun w=>rulerHighBit (unitRulerBits (master w)))
      (texActualSharedUnitTokenMaterial X.B.hr gr)
      (fun w=>rulerLowBit (texHeaderFlags X.B.hd (unitRulerOld X.B.hr (stationarySlotOld gr w))))
      (fun w=>rulerHighBit (texHeaderFlags X.B.hd (unitRulerOld X.B.hr (stationarySlotOld gr w))))
      (Fin.castSucc (texActualEpochStaticBankModeMaterial DG DG.entry)) Bparent
    ∃ p : Packet,p.paid=44 :=
  let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
  let core:=texActualSelectedCompleteFixedCoreChoiceMaterial X kPos K
  let stat:=texActualSelectedCompleteFixedCoreStaticMaterial X kPos K
  let home:=texActualSelectedStartupHomeMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
  let low:=texActualSelectedStartupSlotLowMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
  texActualSelectedCompleteEnlargedColdOuterFirstBoundaryMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    X.basePositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.EP X.C.EG X.C.E X.last
    X.coldA X.coldB X.blank ordinary Bparent X.B.hinner kPos K startupConstant room source coins cmd available0
    core (texActualR6PeekModeMaterial 0 W) (texActualR6PreparedModeMaterial 0 W) (texActualR6ZeroModeMaterial 0 W)
    (texActualR6CoreModeMaterial 0 W 0 (texActualR6StartupSentinelProducerLocalMaterial W
      (texActualSelectedCompleteFixedAllocatorStopChoiceMaterial k K)))
    (texActualR6CoreModeMaterial 0 W 0 (texActualR6StartupSentinelHomeLocalMaterial W 0))
    (texActualR6CoreModeMaterial 0 W 0 (texActualR6StartupSentinelHomeLocalMaterial W 1))
    (texActualR6ReturnedModeMaterial 0 W) home low stat.1 stat.2.1 stat.2.2.1 stat.2.2.2.1 stat.2.2.2.2.1
    stat.2.2.2.2.2.1 stat.2.2.2.2.2.2.1 stat.2.2.2.2.2.2.2

end TwoTapes.Physical.Preparation
