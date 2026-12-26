module
public import WindowTexActualEpochSelectedColdUnit44FromPackedMaterial
public import WindowTexActualOuterMeasuredColdUnit44BlockMaterial
public import WindowTexActualOuterColdUnitClosedFieldsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- From one already attained cold opening and its one packed
actual unit13 witness, construct the actual measured cold44
prefix and true closed next initializer. The explicit opaque
core and phase tables are the same throughout; the actual
selected cold44 closure is not re-proved. -/
theorem texActualSelectedColdOuterFirstPrefixFromPackedMaterial {q perm guides base p h k g opening closing : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k → Fin g×Bool)) (EG : Fin guides≃(Fin k → Bool))
    (E : Fin p≃(Fin k → Fin g×Bool))
    (blank : Fin g) (coldB : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (Bparent : Int) (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))))
    (kPos : 0<k) (K blocks price : Nat)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (logical : TexActualVirtualRecordMaterial k g)
    (arena : Nat) (price15 : 15≤price) (origin : Fin 2→Int)
    (cold : ∀ j,logical.head j=0) :
    let ownsA:=TexActualOuterEpochArenaWithinMaterial (origin 0) arena (2^0)
    let ownsB:=TexActualOuterEpochArenaWithinMaterial (origin 1) arena (2^0)
    (∀ z,(-2:Int)≤z → z≤2 → ownsA z) →
    (∀ i≤4, ownsB (Bparent+Int.ofNat i)) → ownsB (Bparent-1) →
    let gr:=texEpochRecordGuidePos hg
    let A:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)
    let extra:=texActualEpochGlobalExtraMaterial opening closing
    let H:=texChildHeaderPackedWriter hd
    let rawToken:=fun w=>H.token (unitRulerOld hr (stationarySlotOld gr w))
    ∀ (core : Table q A B) (T : TexActualEpochGlobalPhaseTablesMaterial A B opening closing)
      (peek rootEntry zero producerOld liveOld doneOld returnedOld : Fin q)
      (home low : Fin (TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)) → Bool),
    T.unitClose=texActualEpochUnitRootCloseMasterProductTwelveTableMaterial ha0 hN hw ha hA hp hd hh hr hg EP E →
    peek≠producerOld → peek≠liveOld → zero≠returnedOld → returnedOld≠peek → peek≠zero →
    returnedOld≠producerOld → returnedOld≠liveOld →
    (∀ x y,core returnedOld x y=⟨peek,x,y,.stay,.left⟩) →
    ∀ (seed : Configuration (q+extra+1) A B),
    let S:=texActualEpochSentinelTableMaterial core (texActualLaneGuideCallerCode gr) rawToken T peek rootEntry zero
      (phaseSpliceOldMode extra producerOld) (phaseSpliceOldMode extra liveOld) (phaseSpliceOldMode extra doneOld) home low
    let R:=run S seed
    let out:=R 16
    let readA:=texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP
    let _guideA:=texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG
    let _readB:=texActualSharedUnitLaneMaterial hp hd hh hr gr E
    let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let zeroMode:=texActualEpochSentinelOldModeMaterial opening closing zero
    let returned:=texActualEpochSentinelOldModeMaterial opening closing returnedOld
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase (UnitRulerB base))))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let baseCodec:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec baseCodec hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w j=>V.symbol (U.keepB w) j
    let marked:=fun w j=>V.marked (U.keepB w) j
    let token:=fun w=>U.token (U.keepB w)
    let _first:=fun w=>U.first (U.keepB w)
    let _last:=fun w=>U.last (U.keepB w)
    let put:=texActualSharedUnitPutMaterial hp hd hh hr gr E
    let stationary:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp h0 hc hb hB hd hh hr hg
    let recordLeft:=texEpochRecordLeftRead hg
    let permanentA:=fun w : Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inl x)=>some (texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp x)
      | _=>none
    let unit:=texActualEpochFixedUnitBankMaterial (a:=A) blank read put
    let launch:=texActualEpochFixedUnitLaunchMaterial coldB
    let P:=texUnitSplitOriginalProgram S zeroMode returned launch high unit
    let wrap (x : Configuration (q+extra+1) A B):=texActualNonrootPhysicalWrap (u:=10*B^5+1) x (0:Fin 1) 0 0 0 (none : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    TexEpochMeasuredBankCut S seed 16 zeroMode ownsA ownsB →
    texActualLaneGuideCallerCode gr (out.tapeB (Bparent-1))=0 →
    (∀ z j,readA (out.tapeA z) j=(logical.data j z,decide (z=0))) →
    (let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (out.tapeB Bparent);
      rulerLowBit (unitRulerBits w)=true∧rulerHighBit (unitRulerBits w)=true) →
    rawToken (out.tapeB (Bparent-1))=false →
    ∀ witness : TexActualUnit13RunWitnessMaterial (q+extra+1) 1 A B k g,
      TexActualUnit13EndpointMaterial P source coins returned read marked token permanentA stationary recordLeft
        0 price 0 K (blocks+15) 0 Bparent out logical (0:Fin 1) 0 0 0 none ownsA ownsB
        witness.finish witness.virt witness.ord witness.coin witness.cursor witness.latch witness.rows witness.logicalOut witness.tree →
      let after (x : Configuration (q+extra+1) A B):=texActualNonrootPhysicalWrap (u:=10*B^5+1) x witness.virt witness.ord witness.coin witness.cursor witness.latch
      let nextRun:=run S witness.finish
      let result:=nextRun 15
      let DG:=texActualEpochNamedBankMaterial q T 4
      let allRows:=(texTwoTapeOriginalQuietReports R 0 0 0 16++witness.rows)++texTwoTapeOriginalQuietReports nextRun witness.cursor witness.ord 0 15
      let master:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg
      ∃ reports,
        TexActualOuterMeasuredPrefixMaterial P source coins price arena 1 44 origin (wrap seed) (after result)
          allRows logical witness.logicalOut reports [witness.tree] ∧
        TexActualOuterClosedEpochChartsMaterial readA
          (fun w=>rulerLowBit (unitRulerBits (master w))) (fun w=>rulerHighBit (unitRulerBits (master w)))
          (texActualSharedUnitTokenMaterial hr gr)
          (fun w=>rulerLowBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w))))
          (fun w=>rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w))))
          (Fin.castSucc (texActualEpochStaticBankModeMaterial DG DG.entry)) Bparent 0 result witness.logicalOut :=by
  intro ownsA ownsB nearA nearB ownCaller gr A B extra H rawToken core T peek rootEntry zero producerOld liveOld doneOld returnedOld home low
    tableEq peekProd peekLive zeroReturned retPeek peekZero retProd retLive retRow seed S R out readA _guideA _readB high zeroMode returned
    raw baseCodec U V read marked token _first _last put stationary recordLeft permanentA unit launch P wrap
    openCut code perm masterBits callerToken witness actualUnit after nextRun result DG allRows master
  have closedWork:=texActualEpochSelectedColdUnit44FromPackedMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG E blank coldB Bparent hinner
    kPos K blocks price source coins logical ownsA ownsB ownsA (fun z lo hi=>⟨nearA z lo hi,nearA z lo hi⟩) nearB ownCaller
    core T peek rootEntry zero producerOld liveOld doneOld returnedOld home low tableEq peekProd peekLive zeroReturned retPeek peekZero retProd retLive retRow
    seed openCut code witness actualUnit
  have closeFields:=closedWork.1
  have work:=closedWork.2.1
  have visits:=closedWork.2.2
  have resultEq:=closeFields.1
  have localA:=closeFields.2.2.2.1
  have localB:=closeFields.2.2.2.2.1
  have localCopy:=closeFields.2.2.2.2.2.1
  have localBheld:=closeFields.2.2.2.2.2.2.1
  have localExterior:=closeFields.2.2.2.2.2.2.2.2.1
  have completedPacket:=texActualOuterMeasuredColdUnit44BlockMaterial S zeroMode returned launch high unit source coins
    read marked token permanentA stationary recordLeft price K (blocks+15) arena price15 origin 0 Bparent seed (0:Fin 1) logical witness actualUnit work visits
  let reports:=Classical.choose completedPacket
  have completed:=(Classical.choose_spec completedPacket).2
  have mode : result.state=Fin.castSucc (texActualEpochStaticBankModeMaterial DG DG.entry):=congrArg Configuration.state resultEq
  have aEcho : result.headA=witness.finish.headA:=(congrArg Configuration.headA resultEq).trans localA
  have bEcho : result.headB=witness.finish.headB:=(congrArg Configuration.headB resultEq).trans localB
  have bHeld : result.tapeB=witness.finish.tapeB:=(congrArg Configuration.tapeB resultEq).trans localBheld
  have copied (i : Nat) (hi : i<5) (j : Fin k) :
      readA (result.tapeA (witness.finish.headA-2+Int.ofNat i)) j=
      texActualSharedUnitLaneMaterial hp hd hh hr gr E (witness.finish.tapeB (witness.finish.headB+Int.ofNat i)) j:=by
    exact (congrArg (fun tape : Int→Fin A=>readA (tape (witness.finish.headA-2+Int.ofNat i)) j)
      (congrArg Configuration.tapeA resultEq)).trans (localCopy i hi j)
  have outside (z : Int) (off : z<witness.finish.headA-2 ∨ witness.finish.headA+2<z) : result.tapeA z=witness.finish.tapeA z:=by
    exact (congrFun (congrArg Configuration.tapeA resultEq) z).trans (localExterior z off)
  have chart:=texActualOuterColdUnitClosedFieldsMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG E raw P source coins returned
    (Fin.castSucc (texActualEpochStaticBankModeMaterial DG DG.entry)) price K (blocks+15) Bparent out result logical (0:Fin 1)
    ownsA ownsB witness cold perm masterBits callerToken mode aEcho bEcho bHeld copied outside actualUnit
  exact ⟨reports,completed,chart⟩

end TwoTapes.Physical.Preparation
