module
public import WindowTexActualSelectedEpochUnitReturnMeasuredEndpointOnBankMaterial
public import WindowTexActualUnit13PackedWitnessMaterial
public import WindowTexActualUnit13ReturnedPhysicalCustodyMaterial
public import WindowTexActualSelectedFrameI1RawColumnsMaterial
public import WindowTexActualSelectedFixedUnitEndpointMaterial
public import WindowTexActualColdUnit44MeasuredWorkJoinMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual cold44 continuation of the same attained opening
and one packed actual unit13. The chosen physical bank, unit
receipt and source Work are fixed from outset. Literal selected
unitClose has its genuine measured 11 local rows and real
15 global return/close ticks. Exact 44 Work and all visits,
physical close fields and same witness; no second receipt. -/
theorem texActualEpochSelectedColdUnit44FromPackedMaterial {q perm guides base p h k g opening closing : Nat}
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
    (ownsA ownsB writesA : Int → Prop)
    (leaseA : ∀ z,(-2:Int)≤z → z≤2 → ownsA z∧writesA z)
    (leaseB : ∀ i≤4,ownsB (Bparent+Int.ofNat i)) (callerOwn : ownsB (Bparent-1)) :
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
    let guideA:=texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG
    let readB:=texActualSharedUnitLaneMaterial hp hd hh hr gr E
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
    ∀ witness : TexActualUnit13RunWitnessMaterial (q+extra+1) 1 A B k g,
      TexActualUnit13EndpointMaterial P source coins returned read marked token permanentA stationary recordLeft
        0 price 0 K (blocks+15) 0 Bparent out logical (0:Fin 1) 0 0 0 none ownsA ownsB
        witness.finish witness.virt witness.ord witness.coin witness.cursor witness.latch witness.rows witness.logicalOut witness.tree →
      let finish:=witness.finish
      let after (x : Configuration (q+extra+1) A B):=texActualNonrootPhysicalWrap (u:=10*B^5+1) x witness.virt witness.ord witness.coin witness.cursor witness.latch
      let localSeed : Configuration 12 A B:=⟨0,finish.tapeA,finish.tapeB,finish.headA,finish.headB⟩
      let closeTable:=texActualEpochUnitRootCloseMasterProductTwelveTableMaterial ha0 hN hw ha hA hp hd hh hr hg EP E
      let closeOut:=run closeTable localSeed 11
      let nextRun:=run S finish
      let result:=nextRun 15
      let DG:=texActualEpochNamedBankMaterial q T 4
      (result=⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DG DG.entry),closeOut.tapeA,closeOut.tapeB,closeOut.headA,closeOut.headB⟩ ∧
      (∀ t<15,(nextRun t).state≠zeroMode) ∧ (∀ t≤15,ownsA (nextRun t).headA∧ownsB (nextRun t).headB) ∧
      closeOut.headA=finish.headA ∧ closeOut.headB=finish.headB ∧
      (∀ i<5,∀ j,readA (closeOut.tapeA (finish.headA-2+Int.ofNat i)) j=readB (finish.tapeB (finish.headB+Int.ofNat i)) j) ∧
      closeOut.tapeB=finish.tapeB ∧
      (∀ z,guideA (closeOut.tapeA z)=guideA (finish.tapeA z)) ∧
      (∀ z,z<finish.headA-2 ∨ finish.headA+2<z → closeOut.tapeA z=finish.tapeA z) ∧
      ∀ z,¬writesA z → closeOut.tapeA z=finish.tapeA z) ∧
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins 44 (wrap seed)=
        some (after result,(texTwoTapeOriginalQuietReports R 0 0 0 16++witness.rows)++texTwoTapeOriginalQuietReports nextRun witness.cursor witness.ord 0 15) ∧
      (∀ t≤44,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap seed)=some (z,rs) →
        ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) :=by
  intro gr A B extra H rawToken core T peek rootEntry zero producerOld liveOld doneOld returnedOld home low
    tableEq peekProd peekLive zeroReturned retPeek peekZero retProd retLive retRow seed S R out readA guideA readB high zeroMode returned
    raw baseCodec U V read marked token _first _last put stationary recordLeft permanentA unit launch P wrap
    openCut code witness actualUnit finish after localSeed closeTable closeOut nextRun result DG
  have custody:=texActualUnit13ReturnedPhysicalCustodyMaterial P source coins returned read marked token permanentA stationary recordLeft
    0 price 0 K (blocks+15) 0 Bparent out logical (0:Fin 1) 0 0 0 none ownsA ownsB finish witness.virt witness.ord witness.coin witness.cursor witness.latch witness.rows witness.logicalOut witness.tree actualUnit
  have fields:=texActualUnit13EndpointFieldsMaterial P source coins returned read marked token permanentA stationary recordLeft
    0 price 0 K (blocks+15) 0 Bparent out logical (0:Fin 1) 0 0 0 none ownsA ownsB finish witness.virt witness.ord witness.coin witness.cursor witness.latch witness.rows witness.logicalOut witness.tree actualUnit
  have ret:=custody.1
  have retA:=custody.2.1
  have retB:=custody.2.2.1
  have callerSame:=custody.2.2.2.1
  have codeAt : texActualLaneGuideCallerCode gr (finish.tapeB (finish.headB-1))=0 :=by
    rw [retB,callerSame]
    exact code
  have noToken : rawToken (finish.tapeB finish.headB)=false :=by
    rw [retB]
    have f:=texActualSelectedFullReaderColumnMaterial hA hp hB hp hd hr hg raw E (finish.tapeB Bparent) (⟨0,kPos⟩ : Fin k)
    exact f.2.2.1.symm.trans custody.2.2.2.2.1
  have closeLeaseA (z : Int) (lo : finish.headA-2≤z) (hi : z≤finish.headA+2) : ownsA z∧writesA z :=by
    rw [retA] at lo hi
    exact leaseA z (by omega) (by omega)
  have closeLeaseB (i : Nat) (hi : i≤4) : ownsB (finish.headB+Int.ofNat i) :=by
    rw [retB]
    exact leaseB i hi
  have closeLeft : ownsB (finish.headB-1) :=by rw [retB]; exact callerOwn
  have physicalClose:=texActualSelectedEpochUnitReturnMeasuredEndpointOnBankMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG E
    core T returnedOld peek rootEntry zero producerOld liveOld doneOld home low tableEq retPeek (Ne.symm zeroReturned) peekZero retProd retLive peekProd peekLive retRow
    finish ownsA ownsB writesA ret codeAt noToken closeLeaseA closeLeaseB closeLeft
  have work:=texActualColdUnit44MeasuredWorkJoinMaterial S zeroMode returned launch high unit source coins seed finish (0:Fin 1) witness.virt 0 0 0
    witness.ord witness.coin witness.cursor none witness.latch witness.rows ownsA ownsB
    openCut.first openCut.visited physicalClose.2.1 physicalClose.2.2.1 fields.2.2.2.1
    (fun t ht z rs h=>(fields.2.2.2.2.2.2.2.1 t ht z rs h).1)
  exact ⟨physicalClose,work.1,work.2⟩


end TwoTapes.Physical.Preparation
