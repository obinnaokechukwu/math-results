module
public import WindowTexActualSelectedCompleteFixedColdBoundaryChoiceMaterial
public import WindowTexActualSelectedCompleteFixedRecursiveI4FromPositiveLocalMaterial
public import WindowTexActualSelectedEnlargedOuterNextPositiveEnrichedOpenedPacketMaterial
public import WindowTexActualRootPositiveReceiptReturnedChartPacketMaterial
public import WindowTexActualRootPositiveReturnedPacketClosingInputsMaterial
public import WindowTexActualSelectedEnlargedPositiveClosingPacketMaterial
public import WindowTexActualOuterPositiveBoundaryFromThreePacketsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- This is only a definitional name for the exact existing
compact closed-boundary packet specialized to the once-selected
literal X and P. The physical start, original logical input, arena,
price, source, and cold coordinates are the same for every epoch. -/
abbrev texActualSelectedCompleteFixedOuterBoundaryChoiceMaterial {k g : Nat}
    (X : TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (kPos : 0<k)
    (K startupConstant : Nat) (ordinary : Int→Fin g) (D0 : Int)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable) (s : Nat):Type:=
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
  let logical : TexActualVirtualRecordMaterial k g:=⟨fun j z=>if j.val=0 then ordinary z else X.blank,fun _=>0⟩
  let readA:=texActualRootSelectedPermanentReadMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.C.EP
  let master:=texActualRootEpochMasterBReadMaterial X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr X.C.hPositive
  let gr:=texEpochRecordGuidePos X.C.hPositive
  let P:=texActualSelectedCompleteFixedProgramChoiceMaterial X kPos K
  let wrap (x : Configuration (q+extra+1) A B):=texActualNonrootPhysicalWrap (u:=10*B^5+1) x (0:Fin 1) 0 0 0
    (none : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
  let DG:=texActualEpochNamedBankMaterial q T 4
  let arena:=texActualOuterEpochArenaRadiusMaterial k K
  let origin : Fin 2→Int:=fun i=>if i=0 then 0 else D0
  let price:=texOriginalActualFixedGlobalPrice k K (k+10) startupConstant
  TexActualOuterMeasuredClosedBoundaryPacketMaterial P source coins price arena s origin (wrap seed) logical readA
    (fun w=>rulerLowBit (unitRulerBits (master w))) (fun w=>rulerHighBit (unitRulerBits (master w)))
    (texActualSharedUnitTokenMaterial X.B.hr gr)
    (fun w=>rulerLowBit (texHeaderFlags X.B.hd (unitRulerOld X.B.hr (stationarySlotOld gr w))))
    (fun w=>rulerHighBit (texHeaderFlags X.B.hd (unitRulerOld X.B.hr (stationarySlotOld gr w))))
    (Fin.castSucc (texActualEpochStaticBankModeMaterial DG DG.entry)) D0

/-- Exactly the positive-local antecedent of the already native
selected complete strong induction, specialized to the actual
epoch's date and the actual fixed root writable arenas. This is a
proposition name only. No positive local recursive result is
proved by this abbreviation; all strict child leases, physical
End/Left charts and same decoded P remain literal. -/
abbrev TexActualSelectedCompleteFixedPositiveLocalEpochMaterial {k g : Nat}
    (X : TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk : 0<k)
    (K startupConstant epoch : Nat) (D0 : Int)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable):Prop:=
  let arena:=texActualOuterEpochArenaRadiusMaterial k K
  let writesA:=TexActualOuterEpochArenaWithinMaterial 0 arena (2^epoch)
  let writesB:=TexActualOuterEpochArenaWithinMaterial D0 arena (2^epoch)
  let epochStart:=epochTotal epoch
  let price:=texOriginalActualFixedGlobalPrice k K (k+10) startupConstant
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
  let P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
  let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) X.A.ha X.B.hinner
    (fun _=>false) (fun _=>false) (fun _=>false)
  let base:=texPreparedBankCountCodec X.A.hA X.C.pPositive X.B.hB X.C.pPositive X.B.hd X.B.hr raw
  let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base X.C.hPositive)
  let V:=texNestedChildRecordView X.C.pPositive (⟨fun d l=>(X.C.E d l).1,fun d l=>(X.C.E d l).2⟩ : TexStationaryRecordView X.C.p k g)
  let read:=fun w l=>V.symbol (U.keepB w) l
  let marked:=fun w l=>V.marked (U.keepB w) l
  let token:=fun w=>U.token (U.keepB w)
  let first:=fun w=>U.first (U.keepB w)
  let last:=fun w=>U.last (U.keepB w)
  let recordLeft:=texEpochRecordLeftRead X.C.hPositive
  let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
  let zero:=lift (texActualR6ZeroModeMaterial 0 W)
  let entry:=lift (texActualR6PreparedModeMaterial 0 W)
  let returned:=lift (texActualR6ReturnedModeMaterial 0 W)
  let high:=fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead X.A.ha X.A.hA X.C.pPositive (stationarySlotOld (by decide:0<2) w)))
  let permanentA:=fun w:Option (TexTwoTapeOriginalWord A BSize)=>match w with
    | some (.inl x)=>some (texActualRootSelectedDeepAReadMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive x)
    | _=>none
  let stationaryB:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive
  let recordEnd:=fun w:Fin BSize=>stationaryTaggedSlotLast (texHeaderBody X.B.hd
    (unitRulerOld X.B.hr (stationarySlotOld (texEpochRecordGuidePos X.C.hPositive) w)))
  let contract:=fun (s row:Nat) (A1 Bp:Int) (c:Configuration Q A BSize) (logical:TexActualVirtualRecordMaterial k g)
    (ctrl:Fin 1) (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (aOwner bOwner:Int→Prop) =>
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row s K (k+10+15)
      A1 Bp c logical ordinal cursor aOwner bOwner writesA writesB →
    (∀i≤4*2^s,recordEnd (c.tapeB (Bp+Int.ofNat s+Int.ofNat i))=(if i=4*2^s then (1:Fin 2) else 0)) →
    (∀i≤4*2^s,recordLeft (c.tapeB (Bp+Int.ofNat s+Int.ofNat i))=decide (i=0)) →
    TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
      epochStart price row s K (k+10+15) A1 Bp c logical ctrl ordinal coin cursor latch aOwner bOwner
  ∀ s,0<s → ∀ row A1 Bp c logical ctrl ordinal coin cursor latch,
    let localA:=fun z:Int=>A1≤z∧z<A1+Int.ofNat (K*2^s)
    let localB:=fun z:Int=>Bp≤z∧z<Bp+Int.ofNat ((k+10+15)*2^s)
    (∀ e,e<s → ∀ cr Ac Bchild cc lg virt o co cur lat,
      contract e cr Ac Bchild cc lg virt o co cur lat localA localB) →
    contract s row A1 Bp c logical ctrl ordinal coin cursor latch localA localB

end TwoTapes.Physical.Preparation
