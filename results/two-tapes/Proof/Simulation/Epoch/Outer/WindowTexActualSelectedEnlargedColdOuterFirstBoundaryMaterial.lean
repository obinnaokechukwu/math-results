module
public import WindowTexActualEpochSelectedEnlargedColdUnitServiceMaterial
public import WindowTexActualUnit13PackedWitnessMaterial
public import WindowTexActualSelectedColdOuterFirstPrefixFromPackedMaterial
public import WindowTexActualOuterMeasuredClosedBoundaryPacketMaterial
public import WindowTexActualOuterColdUnitArenaGrantsMaterial
public import WindowTexActualOuterColdUnitClosedFieldsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Construct the genuine first measured epoch on the selected
enlarged fixed core and literal epoch banks. The input program's
actual returned row is the only core property used by the cold
unit. The source's actual first command executes one unit13;
its uniquely packed native receipt is used for measured close,
the exact 44 Work first prefix, and the closed next initializer.
No recursion or future epoch existence is a premise. -/
theorem texActualSelectedEnlargedColdOuterFirstBoundaryMaterial {q perm guides base p h k g opening closing : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hbase : 0<base) (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (D : (Fin (k+1) → Bool)≃Fin h) (EP : Fin perm≃(Fin k → Fin g×Bool)) (EG : Fin guides≃(Fin k → Bool))
    (E : Fin p≃(Fin k → Fin g×Bool))
    (coldA : Fin (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)))
    (coldB : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (blank : Fin g) (ordinary : Int → Fin g) (Bparent : Int)
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))))
    (kPos : 0<k) (K startupConstant : Nat) (Kroom : 8≤K)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (cmd : OriginalPaperParallelAction k (Fin g)) (available0 : source 0=some cmd) :
    let blocks:=k+10
    let arena:=texActualOuterEpochArenaRadiusMaterial k K
    let origin : Fin 2→Int:=fun i=>if i=0 then 0 else Bparent
    let _ownsA:=TexActualOuterEpochArenaWithinMaterial (origin 0) arena (2^0)
    let _ownsB:=TexActualOuterEpochArenaWithinMaterial (origin 1) arena (2^0)
    let price:=texOriginalActualFixedGlobalPrice k K blocks startupConstant
    let gr:=texEpochRecordGuidePos hg
    let A:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)
    ∀ (core : Table q A B) (other : TexActualEpochGlobalPhaseTablesMaterial A B opening closing)
      (peek rootEntry zero producerOld liveOld doneOld returnedOld : Fin q)
      (home low : Fin (TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)) → Bool),
    peek≠producerOld → peek≠liveOld → zero≠returnedOld → returnedOld≠peek → peek≠zero →
    returnedOld≠producerOld → returnedOld≠liveOld →
    (∀ x y,core returnedOld x y=⟨peek,x,y,.stay,.left⟩) →
    let rest : TexActualEpochGlobalPhaseTablesMaterial A B opening closing :=
      {other with unitClose:=texActualEpochUnitRootCloseMasterProductTwelveTableMaterial ha0 hN hw ha hA hp hd hh hr hg EP E}
    let openingTable:=texActualEpochUnitRootOpenMasterProductTwelveTableMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg D EP E
    let T:=texActualEpochUnitOpenAuthorPhasesMaterial hd hr gr rest openingTable
    let extra:=texActualEpochGlobalExtraMaterial opening closing
    let H:=texChildHeaderPackedWriter hd
    let rawToken:=fun w=>H.token (unitRulerOld hr (stationarySlotOld gr w))
    let S:=texActualEpochSentinelTableMaterial core (texActualLaneGuideCallerCode gr) rawToken T peek rootEntry zero
      (phaseSpliceOldMode extra producerOld) (phaseSpliceOldMode extra liveOld) (phaseSpliceOldMode extra doneOld) home low
    let c : Configuration 12 A B:=
      ⟨0,(fun z=>texActualEpochRootProductOrdinaryInputWordMaterial ha0 hN hw ha hA hp EP EG coldA blank (ordinary z)),
        (fun _=>coldB),0,Bparent⟩
    let DO:=texActualEpochNamedBankMaterial q T 0
    let seed : Configuration (q+extra+1) A B:=
      ⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DO c.state),c.tapeA,c.tapeB,c.headA,c.headB⟩
    let R:=run S seed
    let _out:=R 16
    let logical : TexActualVirtualRecordMaterial k g:=⟨fun j z=>if j.val=0 then ordinary z else blank,fun _=>0⟩
    let readA:=texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP
    let _guideA:=texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG
    let _readB:=texActualSharedUnitLaneMaterial hp hd hh hr gr E
    let _endRead:=texActualEpochRootRecordEndReadMaterial hd hh hr hg
    let master:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg
    let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let zeroMode:=texActualEpochSentinelOldModeMaterial opening closing zero
    let _entryMode:=texActualEpochSentinelOldModeMaterial opening closing rootEntry
    let returned:=texActualEpochSentinelOldModeMaterial opening closing returnedOld
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase (UnitRulerB base))))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let baseCodec:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec baseCodec hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w j=>V.symbol (U.keepB w) j
    let _marked:=fun w j=>V.marked (U.keepB w) j
    let _token:=fun w=>U.token (U.keepB w)
    let _first:=fun w=>U.first (U.keepB w)
    let _last:=fun w=>U.last (U.keepB w)
    let put:=texActualSharedUnitPutMaterial hp hd hh hr gr E
    let _stationary:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp h0 hc hb hB hd hh hr hg
    let _recordLeft : Fin B→Bool:=texEpochRecordLeftRead hg
    let _permanentA:=fun w : Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inl x)=>some (texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp x)
      | _=>none
    let unit:=texActualEpochFixedUnitBankMaterial (a:=A) blank read put
    let launch:=texActualEpochFixedUnitLaunchMaterial coldB
    let P:=texUnitSplitOriginalProgram S zeroMode returned launch high unit
    let wrap (x : Configuration (q+extra+1) A B):=texActualNonrootPhysicalWrap (u:=10*B^5+1) x (0:Fin 1) 0 0 0 (none : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    let DG:=texActualEpochNamedBankMaterial q T 4
    let Packet:=TexActualOuterMeasuredClosedBoundaryPacketMaterial P source coins price arena 0 origin (wrap seed) logical readA
      (fun w=>rulerLowBit (unitRulerBits (master w))) (fun w=>rulerHighBit (unitRulerBits (master w)))
      (texActualSharedUnitTokenMaterial hr gr)
      (fun w=>rulerLowBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w))))
      (fun w=>rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w))))
      (Fin.castSucc (texActualEpochStaticBankModeMaterial DG DG.entry)) Bparent
    ∃ p : Packet,p.paid=44 :=by
  intro blocks arena origin _ownsA _ownsB price gr A B core other peek rootEntry zero producerOld liveOld doneOld returnedOld home low
    peekProd peekLive zeroReturned retPeek peekZero retProd retLive retRow rest openingTable T extra H rawToken S c DO seed R _out logical readA _guideA _readB _endRead master high zeroMode
    _entryMode returned raw baseCodec U V read _marked _token _first _last put _stationary _recordLeft _permanentA unit launch P wrap DG Packet
  have grants:=texActualOuterColdUnitArenaGrantsMaterial k K startupConstant Bparent
  have price15 : 15≤price := grants.1
  have nearA : ∀ z,(-2:Int)≤z → z≤2 → _ownsA z := grants.2.1
  have nearB : ∀ i≤4,_ownsB (Bparent+Int.ofNat i) := grants.2.2.1
  have ownZero : _ownsA 0 := grants.2.2.2.1
  have ownCaller : _ownsB (Bparent-1) := grants.2.2.2.2.1
  have slot : ∀ z,0≤z → z<Int.ofNat K → _ownsA z := grants.2.2.2.2.2.1
  have frame : ∀ z,Bparent≤z → z<Bparent+Int.ofNat (blocks+15) → _ownsB z := grants.2.2.2.2.2.2.1
  have price13 : 13≤price:= le_trans (by decide : 13≤15) price15
  have service:=texActualEpochSelectedEnlargedColdUnitServiceMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg D EP EG E coldA coldB blank ordinary Bparent
    hinner kPos K blocks price Kroom price13 source coins cmd available0 _ownsA _ownsB _ownsA _ownsB nearA
    (fun i hi=>⟨nearB i hi,nearB i hi⟩) ownZero ownCaller ownCaller
    (fun z lo hi=>⟨slot z lo hi,slot z lo hi⟩) (fun z lo hi=>⟨frame z lo hi,frame z lo hi⟩)
    core other peek rootEntry zero producerOld liveOld doneOld returnedOld home low peekProd peekLive zeroReturned
  have openCut : TexEpochMeasuredBankCut S seed 16 zeroMode _ownsA _ownsB := service.1
  have perm : ∀ z j,readA (_out.tapeA z) j=(logical.data j z,decide (z=0)) := service.2.2.1
  have masterBits : rulerLowBit (unitRulerBits (master (_out.tapeB Bparent)))=true ∧ rulerHighBit (unitRulerBits (master (_out.tapeB Bparent)))=true :=
    service.2.2.2.2.1
  have code : texActualLaneGuideCallerCode gr (_out.tapeB (Bparent-1))=0 := service.2.2.2.2.2.1
  have callerToken : rawToken (_out.tapeB (Bparent-1))=false := service.2.2.2.2.2.2.1
  have receipt : TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read _marked _token _first _last _permanentA _stationary _recordLeft
      0 price 0 0 K (blocks+15) 0 Bparent _out logical (0:Fin 1) 0 0 0 none _ownsA _ownsB :=
    service.2.2.2.2.2.2.2.2.2.2
  have packet:=texActualUnit13PackedWitnessFromReceiptMaterial P source coins returned read _marked _token _first _last _permanentA _stationary _recordLeft
    0 price 0 K (blocks+15) 0 Bparent _out logical (0:Fin 1) 0 0 0 none _ownsA _ownsB receipt
  let witness:=Classical.choose packet
  have actualUnit:=Classical.choose_spec packet
  have completedPacket:=texActualSelectedColdOuterFirstPrefixFromPackedMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG E blank coldB Bparent hinner
    kPos K blocks price source coins logical arena price15 origin (fun _=>rfl) nearA nearB ownCaller
    core T peek rootEntry zero producerOld liveOld doneOld returnedOld home low rfl peekProd peekLive zeroReturned retPeek peekZero retProd retLive retRow
    seed openCut code perm masterBits callerToken witness actualUnit
  let reports:=Classical.choose completedPacket
  have measured:=(Classical.choose_spec completedPacket).1
  have chart:=(Classical.choose_spec completedPacket).2
  let result:=run S witness.finish 15
  let rows:=(texTwoTapeOriginalQuietReports R 0 0 0 16++witness.rows)++
    texTwoTapeOriginalQuietReports (run S witness.finish) witness.cursor witness.ord 0 15
  let boundary : Packet:={
    finish:=result
    virt:=witness.virt
    ordinal:=witness.ord
    coin:=witness.coin
    cursor:=witness.cursor
    latch:=witness.latch
    paid:=44
    rows:=rows
    logical:=witness.logicalOut
    reports:=reports
    trees:=[witness.tree]
    measured:=measured
    closed:=chart
  }
  exact ⟨boundary,rfl⟩

end TwoTapes.Physical.Preparation
