module
public import WindowTexActualSelectedEnlargedOuterNextPositiveFromBoundaryMaterial
public import WindowTexActualOuterPositiveRootReachedEnrichedChartsMaterial
public import WindowTexActualOuterEnrichedOpenedRootPacketMaterial
public import WindowTexActualOuterQuietPhysicalPhaseFenceMaterial
public import WindowTexActualOuterMeasuredClosedBoundaryPacketMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Specialize the actual selected next opener to the one compact
measured closed boundary, using its actual physical tapes, clocks,
report history, logical record and exact same fixed full program.
In particular the now actually constructed cold44 boundary
provides this premise at s=0; no new witness of a cold run is
chosen and no recursive service is asserted. -/
theorem texActualSelectedEnlargedOuterNextPositiveEnrichedOpenedPacketMaterial {q perm guides base p h k g : Nat}
    (ha0 : 0<(TexActualEpochBaseAMaterial perm guides)) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)) (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hbase : 0<base) (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool)) (last : Fin k)
    (s K startupConstant : Nat) (D0 : Int) (kPos : 0<k)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (totalSource : ∀ i,∃ cmd,source i=some cmd) (coins : CoinTable)
    (blank : Fin g) (blankWord : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase (UnitRulerB base))))) :
    let _oldN:=2^s
    let _N:=2*_oldN
    let blocks:=k+10
    let SB:=blocks+15
    let arena:=texActualOuterEpochArenaRadiusMaterial k K
    let origin:Fin 2→Int:=fun i=>if i=0 then 0 else D0
    let _ownsA:=TexActualOuterEpochArenaWithinMaterial (origin 0) arena (2^(s+1))
    let _ownsB:=TexActualOuterEpochArenaWithinMaterial (origin 1) arena (2^(s+1))
    let price:=texOriginalActualFixedGlobalPrice k K blocks startupConstant
    let A:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)
    let gr:=texEpochRecordGuidePos hg
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last
    let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg EP EG E
    ∀ (core : Table q A B) (peek rootEntry zero producerOld liveOld doneOld returnedOld : Fin q)
      (home low : Fin (TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))→Bool),
    peek≠producerOld → peek≠liveOld →
    let T:=texActualSelectedCompleteEpochPhaseFactoryMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg EP EG D E last
    let extra:=texActualEpochGlobalExtraMaterial pos.count close.count
    let H:=texChildHeaderPackedWriter hd
    let rawToken:=fun w=>H.token (unitRulerOld hr (stationarySlotOld gr w))
    let S:=texActualEpochSentinelTableMaterial core (texActualLaneGuideCallerCode gr) rawToken T peek rootEntry zero
      (phaseSpliceOldMode extra producerOld) (phaseSpliceOldMode extra liveOld) (phaseSpliceOldMode extra doneOld) home low
    let DG:=texActualEpochNamedBankMaterial q T 4
    let zeroMode:=texActualEpochSentinelOldModeMaterial pos.count close.count zero
    let entryMode:=texActualEpochSentinelOldModeMaterial pos.count close.count rootEntry
    let returned:=texActualEpochSentinelOldModeMaterial pos.count close.count returnedOld
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase (UnitRulerB base))))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let baseCodec:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec baseCodec hg)
    let V:=texNestedChildRecordView hp (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w j=>V.symbol (U.keepB w) j
    let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let lastBit:=fun w=>U.last (U.keepB w)
    let put:=texActualSharedUnitPutMaterial hp hd hh hr gr E
    let unit:=texActualEpochFixedUnitBankMaterial (a:=A) blank read put
    let launch:=texActualEpochFixedUnitLaunchMaterial blankWord
    let P:=texUnitSplitOriginalProgram S zeroMode returned launch high unit
    let readA:=texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP
    let master:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg
    let _Hopen:=texActualRootSelectedPositiveHomeReadyBankMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last
    let _growTable:=texActualRootSelectedEpochGrowRulerTableMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hr hg
    ∀ (start : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl (q+extra+1) (10*B^5+1) 1 k g))
      (TexTwoTapeOriginalWord A B) (OriginalPaperParallelAction k (Fin g)))
      (initial : TexActualVirtualRecordMaterial k g),
    let Packet:=TexActualOuterMeasuredClosedBoundaryPacketMaterial P source coins price arena s origin start initial readA
      (fun w=>rulerLowBit (unitRulerBits (master w))) (fun w=>rulerHighBit (unitRulerBits (master w)))
      (texActualSharedUnitTokenMaterial hr gr)
      (fun w=>rulerLowBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w))))
      (fun w=>rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w))))
      (Fin.castSucc (texActualEpochStaticBankModeMaterial DG DG.entry)) D0
    ∀ old : Packet,
    let bToken:=texActualSharedUnitTokenMaterial hr gr
    let bFirst:=fun w=>rulerLowBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w)))
    let bLast:=fun w=>rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w)))
    let recordLeft : Fin B→Bool:=texEpochRecordLeftRead hg
    let readEnd:=texActualEpochRootRecordEndReadMaterial hd hh hr hg
    Nonempty (TexActualOuterEnrichedOpenedRootPacketMaterial S P source coins arena s K SB origin D0
      old.finish old.virt old.ordinal old.coin old.cursor old.latch old.logical zeroMode entryMode high token first lastBit U V readA
      (texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG)
      (fun w=>rulerLowBit (unitRulerBits (master w))) (fun w=>rulerHighBit (unitRulerBits (master w)))
      bToken bFirst bLast recordLeft readEnd (texActualLaneGuideCallerCode gr)) :=by
  intro _oldN _N blocks SB arena origin _ownsA _ownsB price A B gr pos close core peek rootEntry zero producerOld liveOld doneOld returnedOld home low peekProd peekLive T extra H rawToken S DG
    zeroMode entryMode returned raw baseCodec U V read high token first lastBit put unit launch P readA master _Hopen _growTable
    start initial Packet old bToken bFirst bLast recordLeft readEnd
  let oldN:=_oldN
  let N:=_N
  let ownsA:=_ownsA
  let ownsB:=_ownsB
  let Hopen:=_Hopen
  let growTable:=_growTable
  let closedCfg:=old.finish
  let logical:=old.logical
  let ordinal:=old.ordinal
  let cursor:=old.cursor
  let coin:=old.coin
  let latch:=old.latch
  let c:=phaseSpliceView (0:Fin 2) closedCfg
  let growSeed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 c))
  let growPaid:=(oldN+oldN)+(rulerDoubleCost oldN)+1
  let seed : Configuration (q+extra+1) A B:=⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DG growSeed.state),growSeed.tapeA,growSeed.tapeB,growSeed.headA,growSeed.headB⟩
  let R:=run S seed
  let wrap (x : Configuration (q+extra+1) A B):=texActualNonrootPhysicalWrap (u:=10*B^5+1) x (0:Fin 1) ordinal coin cursor latch
  let growOut:=run growTable growSeed growPaid
  let c5 : Configuration 5 A B:=⟨0,growOut.tapeA,growOut.tapeB,growOut.headA,growOut.headB⟩
  let posSeed:=phaseSpliceOldCfg Hopen.count c5
  have actual:=texActualSelectedEnlargedOuterNextPositiveFromBoundaryMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg EP EG D E last
    s K startupConstant D0 kPos source totalSource coins blank blankWord hinner
    core peek rootEntry zero producerOld liveOld doneOld returnedOld home low peekProd peekLive start initial old
  let loadPaid:=Classical.choose actual
  let rest:=Classical.choose_spec actual
  let homePaid:=Classical.choose rest
  have spec:=Classical.choose_spec rest
  let openPaid:=(2*s+2)+(loadPaid+(4*N+1)+homePaid)
  let posOut:=run pos.table posSeed openPaid
  let seekCfg : Configuration 2 A B:=⟨0,posOut.tapeA,posOut.tapeB,posOut.headA,posOut.headB⟩
  let seekSeed:=phaseSpliceOldCfg 2 seekCfg
  let seekPaid:=1+(s+1)
  let seekTable:=texActualRootHeaderSeekLaunchTableMaterial (a:=A) (texActualRootSelectedHeaderWriterMaterial hd hr hg)
  let seekOut:=run seekTable seekSeed seekPaid
  let authSeed : Configuration 3 A B:=⟨0,seekOut.tapeA,seekOut.tapeB,seekOut.headA,seekOut.headB⟩
  let authTable:=texActualEpochRootCallerAuthorTableMaterial (a:=A) hd hr gr
  let authOut:=run authTable authSeed 2
  let paid:=growPaid+1+(openPaid+1)+(seekPaid+1+(2+1))+1
  let out:=R paid
  let Bp:=D0-Int.ofNat (s+1)
  have result:=spec.2.2
  have physical:=result.1
  have work:=result.2.2
  have scale : N=2^(s+1):=by dsimp [N,oldN]; rw [Nat.pow_succ,Nat.mul_comm]
  have cHome : c.headB=D0:=old.closed.bHome
  have outEq : out=⟨entryMode,authOut.tapeA,authOut.tapeB,authOut.headA,authOut.headB⟩:=physical.2.2.2.2.2.2.2.1
  have authA : authOut.headA=0:=physical.2.2.2.2.2.2.2.2.2.2.1
  have authB : authOut.headB=Bp:=by
    have h : authOut.headB=c.headB-Int.ofNat (s+1):=physical.2.2.2.2.2.2.2.2.2.2.2.1
    rw [cHome] at h
    exact h
  have outA : out.headA=0:=(congrArg Configuration.headA outEq).trans authA
  have outB : out.headB=Bp:=(congrArg Configuration.headB outEq).trans authB
  have i1 : TexActualRecursiveFrameInputMaterial zeroMode entryMode high token first lastBit U V source (epochTotal (s+1)) 0 (s+1) K SB
      0 Bp out logical ordinal cursor ownsA ownsB ownsA ownsB:=by
    change TexActualRecursiveFrameInputMaterial zeroMode entryMode high token first lastBit U V source (epochTotal (s+1)) 0 (s+1) K SB
      0 (D0-Int.ofNat (s+1)) out logical ordinal cursor ownsA ownsB ownsA ownsB
    rw [←cHome]
    exact result.2.1
  have hdr : ∀ i,0<i → i≤s+1 → let w:=authOut.tapeB (D0-Int.ofNat i);bToken w=true∧bFirst w=decide (i=s+1)∧bLast w=decide (i=1):=by
    rw [←cHome]
    exact physical.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ends : ∀ i≤4*2^(s+1),readEnd (authOut.tapeB (D0+Int.ofNat i))=(if i=4*2^(s+1) then 1 else 0):=by
    rw [←scale,←cHome]
    intro i hi
    exact (physical.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi).2.2.2
  have lefts : ∀ i≤4*2^(s+1),recordLeft (authOut.tapeB (D0+Int.ofNat i))=decide (i=0):=by
    rw [←scale,←cHome]
    intro i hi
    exact (physical.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi).2.1
  have guide : ∀ z,(-3:Int)*Int.ofNat (2^(s+1))≤z → z≤3*Int.ofNat (2^(s+1)) → ∀ j,
    texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (authOut.tapeA z) j=decide (z=logical.head j-2*Int.ofNat (2^(s+1))):=by
    rw [←scale]
    exact physical.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ruler : ∀ i<2^(s+1),let w:=master (authOut.tapeB (D0+Int.ofNat i));
    rulerLowBit (unitRulerBits w)=decide (i=0)∧rulerHighBit (unitRulerBits w)=decide (i+1=2^(s+1)):=by
    rw [←scale,←cHome]
    exact physical.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have enriched:=texActualOuterPositiveRootReachedEnrichedChartsMaterial zeroMode entryMode high token first lastBit U V source
    (epochTotal (s+1)) (s+1) K SB ordinal cursor (by omega) D0 Bp rfl out authOut logical ownsA ownsB ownsA ownsB
    readA (texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG)
    (fun w=>rulerLowBit (unitRulerBits (master w))) (fun w=>rulerHighBit (unitRulerBits (master w)))
    bToken bFirst bLast recordLeft readEnd (texActualLaneGuideCallerCode gr) c.tapeA
    (congrArg Configuration.tapeA outEq) (congrArg Configuration.tapeB outEq) outB authB i1 old.closed.permanent physical.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    guide ruler hdr ends lefts ⟨physical.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,physical.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have seedEq : seed=old.finish:=physical.1
  have runEq : R=run S old.finish:=congrArg (run S) seedEq
  have virtZero : old.virt=(0:Fin 1):=Subsingleton.elim _ _
  have actualWork (t : Nat) (ht : t≤paid) :
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins t
        (texActualNonrootPhysicalWrap (u:=10*B^5+1) old.finish old.virt old.ordinal old.coin old.cursor old.latch)=
        some (texActualNonrootPhysicalWrap (u:=10*B^5+1) (run S old.finish t) old.virt old.ordinal old.coin old.cursor old.latch,
          texTwoTapeOriginalQuietReports (run S old.finish) old.cursor old.ordinal 0 t):=by
    rw [virtZero,←runEq]
    exact work t ht
  have physicalVisits : ∀ t≤paid,ownsA (run S old.finish t).headA∧ownsB (run S old.finish t).headB:=by
    rw [←runEq]
    exact physical.2.2.2.2.2.2.2.2.2.1
  have workFence:=texActualOuterQuietPhysicalPhaseFenceMaterial P source coins arena (s+1) paid origin (run S old.finish)
    old.virt old.ordinal old.coin old.cursor old.latch
    (texActualNonrootPhysicalWrap (u:=10*B^5+1) old.finish old.virt old.ordinal old.coin old.cursor old.latch)
    physicalVisits actualWork
  have loadBound : loadPaid≤43*2^(s+1)+5+(k*(20*2^(s+1)+4)+(16*2^(s+1)+3)):=by rw [←scale]; exact spec.1
  have homeBound : homePaid≤3*2^(s+1)+2:=by rw [←scale]; exact spec.2.1
  have paidShape : paid=growPaid+1+((2*s+2)+(loadPaid+(4*2^(s+1)+1)+homePaid)+1)+(1+(s+1)+1+(2+1))+1:=by rw [←scale]
  let packed : TexActualOuterEnrichedOpenedRootPacketMaterial S P source coins arena s K SB origin D0
      old.finish old.virt old.ordinal old.coin old.cursor old.latch old.logical zeroMode entryMode high token first lastBit U V readA
      (texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG)
      (fun w=>rulerLowBit (unitRulerBits (master w))) (fun w=>rulerHighBit (unitRulerBits (master w)))
      bToken bFirst bLast recordLeft readEnd (texActualLaneGuideCallerCode gr):={
    growPaid:=growPaid
    loadPaid:=loadPaid
    homePaid:=homePaid
    paid:=paid
    growClock:=physical.2.1
    loadBound:=loadBound
    homeBound:=homeBound
    paidShape:=paidShape
    finish:=out
    finishEq:=congrFun runEq paid
    headA:=outA
    headB:=outB
    authored:=authOut
    authoredEq:=outEq
    frame:=enriched.1
    endChart:=enriched.2.1
    leftChart:=enriched.2.2.1
    permanent:=enriched.2.2.2.1
    guide:=enriched.2.2.2.2.1
    master:=enriched.2.2.2.2.2.1
    header:=enriched.2.2.2.2.2.2.1
    callerCode:=enriched.2.2.2.2.2.2.2.1
    callerToken:=enriched.2.2.2.2.2.2.2.2.1
    rootToken:=enriched.2.2.2.2.2.2.2.2.2
    actualWork:=actualWork
    visits:=workFence.2.2
  }
  exact ⟨packed⟩

end TwoTapes.Physical.Preparation
