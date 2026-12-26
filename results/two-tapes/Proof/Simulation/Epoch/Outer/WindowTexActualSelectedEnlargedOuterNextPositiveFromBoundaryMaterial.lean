module
public import WindowTexActualSelectedEnlargedOuterNextPositiveRootOpeningMaterial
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
theorem texActualSelectedEnlargedOuterNextPositiveFromBoundaryMaterial {q perm guides base p h k g : Nat}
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
    let oldN:=2^s
    let N:=2*oldN
    let blocks:=k+10
    let SB:=blocks+15
    let arena:=texActualOuterEpochArenaRadiusMaterial k K
    let origin:Fin 2→Int:=fun i=>if i=0 then 0 else D0
    let ownsA:=TexActualOuterEpochArenaWithinMaterial (origin 0) arena (2^(s+1))
    let ownsB:=TexActualOuterEpochArenaWithinMaterial (origin 1) arena (2^(s+1))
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
    let Hopen:=texActualRootSelectedPositiveHomeReadyBankMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last
    let growTable:=texActualRootSelectedEpochGrowRulerTableMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hr hg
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
    ∃ loadPaid homePaid,loadPaid≤43*N+5+(k*(20*N+4)+(16*N+3)) ∧ homePaid≤3*N+2 ∧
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
      (seed=closedCfg ∧ growPaid=7*oldN+2 ∧
      seed.state=Fin.castSucc (texActualEpochStaticBankModeMaterial DG DG.entry) ∧ seed.tapeA=c.tapeA ∧ seed.tapeB=c.tapeB ∧ seed.headA=c.headA ∧ seed.headB=c.headB ∧
      out=⟨entryMode,authOut.tapeA,authOut.tapeB,authOut.headA,authOut.headB⟩ ∧
      (∀ t<paid,(R t).state≠zeroMode) ∧ (∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB) ∧
      authOut.headA=0 ∧ authOut.headB=c.headB-Int.ofNat (s+1) ∧
      (∀ i,0<i → i≤s+1 → let w:=authOut.tapeB (c.headB-Int.ofNat i);
        let code:=texActualRootUnaryHeaderReadMaterial hr hg w
        texActualSharedUnitTokenMaterial hr gr w=true ∧ rulerLowBit (texHeaderFlags hd code)=decide (i=s+1) ∧
        rulerHighBit (texHeaderFlags hd code)=decide (i=1)) ∧
      (∀ i≤4*N,let z:=c.headB+Int.ofNat i
        (∀ j,texActualSharedUnitLaneMaterial hp hd hh hr gr E (authOut.tapeB z) j=(logical.data j (logical.head j-2*Int.ofNat N+Int.ofNat i),decide (i=2*N))) ∧
        texEpochRecordLeftRead hg (authOut.tapeB z)=decide (i=0) ∧
        (∀ j : Fin (k+1),texEpochLaneGuideRead D hg (authOut.tapeB z) j=false) ∧
        texActualEpochRootRecordEndReadMaterial hd hh hr hg (authOut.tapeB z)=(if i=4*N then (1:Fin 2) else 0)) ∧
      (∀ z,texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (authOut.tapeA z)=texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c.tapeA z)) ∧
      (∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ∀ j,
        texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (authOut.tapeA z) j=decide (z=logical.head j-2*Int.ofNat N)) ∧
      (∀ i<N,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (authOut.tapeB (c.headB+Int.ofNat i))
        rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N)) ∧
      texActualLaneGuideCallerCode gr (authOut.tapeB (authOut.headB-1))=0 ∧ rawToken (authOut.tapeB (authOut.headB-1))=false ∧
      H.first (unitRulerOld hr (stationarySlotOld gr (authOut.tapeB (authOut.headB-1))))=false ∧ H.last (unitRulerOld hr (stationarySlotOld gr (authOut.tapeB (authOut.headB-1))))=false) ∧
      TexActualRecursiveFrameInputMaterial zeroMode entryMode high token first lastBit U V source (epochTotal (s+1)) 0 (s+1) K SB
        0 (c.headB-Int.ofNat (s+1)) out logical ordinal cursor ownsA ownsB ownsA ownsB ∧
      (∀ t≤paid,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap closedCfg)=
        some (wrap (R t),texTwoTapeOriginalQuietReports R cursor ordinal 0 t)) :=by
  intro oldN N blocks SB arena origin ownsA ownsB price A B gr pos close core peek rootEntry zero producerOld liveOld doneOld returnedOld home low peekProd peekLive T extra H rawToken S DG
    zeroMode entryMode returned raw baseCodec U V read high token first lastBit put unit launch P readA master Hopen growTable
    start initial Packet old closedCfg logical ordinal cursor coin latch c growSeed growPaid seed R wrap growOut c5 posSeed
  have virtZero : old.virt=(0:Fin 1):=Subsingleton.elim _ _
  have measured : TexActualOuterMeasuredPrefixMaterial P source coins price arena (s+1) old.paid origin start (wrap closedCfg)
      old.rows initial logical old.reports old.trees:=by
    simpa only [virtZero] using old.measured
  exact texActualSelectedEnlargedOuterNextPositiveRootOpeningMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg EP EG D E last
    s K startupConstant D0 kPos source totalSource coins ordinal cursor coin latch logical blank blankWord hinner
    core peek rootEntry zero producerOld liveOld doneOld returnedOld home low peekProd peekLive closedCfg
    start old.rows initial old.reports old.trees old.paid measured old.closed

end TwoTapes.Physical.Preparation
