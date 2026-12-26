module
public import WindowTexActualSelectedEnlargedPositiveClosingWorkFieldsMaterial
public import WindowTexActualOuterPositiveClosingPhasePacketMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Package the true measured closing phase of the actual
selected fixed P. The native selected closing Work theorem
supplies its one actual paid endpoint and full closed chart.
No local closing bank is replayed or postulated. -/
theorem texActualSelectedEnlargedPositiveClosingPacketMaterial {q perm guides base p h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hbase : 0<base) (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool)) (last : Fin k)
    (s K : Nat) (D0 : Int) (sPos : 0<s) (kPos : 0<k)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (input output : TexActualVirtualRecordMaterial k g) (reports : List (Fin k→Fin g))
    (virt : Fin 1) (ord co cur date : Nat) (lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (actualVirtual : texActualVirtualRun source (2^s) date input=some (output,reports))
    (blank : Fin g) (blankWord : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase (UnitRulerB base))))) :
    let N:=2^s
    let arena:=texActualOuterEpochArenaRadiusMaterial k K
    let origin : Fin 2→Int:=fun i=>if i=0 then 0 else D0
    let _ownsA:=TexActualOuterEpochArenaWithinMaterial (origin 0) arena N
    let _ownsB:=TexActualOuterEpochArenaWithinMaterial (origin 1) arena N
    let A:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)
    let gr:=texEpochRecordGuidePos hg
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last
    let close:=texActualRootSelectedEpochPositiveCloseStaticMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG E
    let T:=texActualSelectedCompleteEpochPhaseFactoryMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg EP EG D E last
    let extra:=texActualEpochGlobalExtraMaterial pos.count close.count
    let H:=texChildHeaderPackedWriter hd
    let rawToken:=fun w=>H.token (unitRulerOld hr (stationarySlotOld gr w))
    ∀ (core : Table q A B) (returned peek rootEntry zero producerOld liveOld doneOld : Fin q)
      (home low : Fin (TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))→Bool),
    returned≠peek → returned≠zero → peek≠zero → returned≠producerOld → returned≠liveOld → peek≠producerOld → peek≠liveOld →
    (∀ x y,core returned x y=⟨peek,x,y,.stay,.left⟩) →
    ∀ (c : Configuration (q+extra+1) A B),
    c.state=texActualEpochSentinelOldModeMaterial pos.count close.count returned → c.headA=0 →
    c.headB=D0-Int.ofNat s →
    texActualLaneGuideCallerCode gr (c.tapeB (c.headB-1))=0 → rawToken (c.tapeB c.headB)=true →
    (∀ j,-Int.ofNat (N-1)≤input.head j) → (∀ j,input.head j≤Int.ofNat (N-1)) →
    let readA:=texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP
    let master:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg
    let bToken:=texActualSharedUnitTokenMaterial hr gr
    let bFirst:=fun w=>rulerLowBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w)))
    let bLast:=fun w=>rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w)))
    (∀ z j,readA (c.tapeA z) j=(input.data j z,decide (z=input.head j))) →
    (∀ i<s,let w:=c.tapeB (c.headB+Int.ofNat i);bToken w=true∧bFirst w=decide (i=0)∧bLast w=decide (i+1=s)) →
    (∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ∀ j,
      texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (c.tapeA z) j=decide (z=input.head j-2*Int.ofNat N)) →
    (∀ i≤4*N,texActualEpochRootRecordEndReadMaterial hd hh hr hg (c.tapeB (c.headB+Int.ofNat s+Int.ofNat i))=(if i=4*N then (1:Fin 2) else 0)) →
    (∀ i≤4*N,texEpochRecordLeftRead hg (c.tapeB (c.headB+Int.ofNat s+Int.ofNat i))=decide (i=0)) →
    (∀ i≤4*N,∀ j,let z:=input.head j-2*Int.ofNat N+Int.ofNat i;
      texActualSharedUnitLaneMaterial hp hd hh hr gr E (c.tapeB (c.headB+Int.ofNat s+Int.ofNat i)) j=
        (output.data j z,decide (z=output.head j))) →
    (∀ i<N,let w:=master (c.tapeB (c.headB+Int.ofNat s+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N)) →
    let S:=texActualEpochSentinelTableMaterial core (texActualLaneGuideCallerCode gr) rawToken T peek rootEntry zero
      (phaseSpliceOldMode extra producerOld) (phaseSpliceOldMode extra liveOld) (phaseSpliceOldMode extra doneOld) home low
    let DG:=texActualEpochNamedBankMaterial q T 4
    let _R:=run S c
    let zeroMode:=texActualEpochSentinelOldModeMaterial pos.count close.count zero
    let returnedMode:=texActualEpochSentinelOldModeMaterial pos.count close.count returned
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase (UnitRulerB base))))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let baseCodec:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec baseCodec hg)
    let V:=texNestedChildRecordView hp (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w j=>V.symbol (U.keepB w) j
    let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let put:=texActualSharedUnitPutMaterial hp hd hh hr gr E
    let unit:=texActualEpochFixedUnitBankMaterial (a:=A) blank read put
    let launch:=texActualEpochFixedUnitLaunchMaterial blankWord
    let P:=texUnitSplitOriginalProgram S zeroMode returnedMode launch high unit
    let _wrap (x : Configuration (q+extra+1) A B):=texActualNonrootPhysicalWrap (u:=10*B^5+1) x virt ord co cur lat
    Nonempty (TexActualOuterPositiveClosingPhasePacketMaterial S P source coins arena s origin D0
      c virt ord co cur lat output (Fin.castSucc (texActualEpochStaticBankModeMaterial DG DG.entry)) readA
      (fun w=>rulerLowBit (unitRulerBits (master w))) (fun w=>rulerHighBit (unitRulerBits (master w))) bToken bFirst bLast) :=by
  intro N arena origin _ownsA _ownsB A B gr pos close T extra H rawToken core returned peek rootEntry zero producerOld liveOld doneOld home low
    retPeek retZero peekZero retProd retLive peekProd peekLive retRow c atRet aHome bHome code hasToken minCenter maxCenter readA master bToken bFirst bLast
    permanent header guide endChart leftChart cols ruler S DG _R zeroMode returnedMode raw baseCodec U V read high put unit launch P _wrap
  have measured:=texActualSelectedEnlargedPositiveClosingWorkFieldsMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg EP EG D E last
    s K D0 sPos kPos source coins input output reports virt ord co cur date lat actualVirtual blank blankWord hinner
    core returned peek rootEntry zero producerOld liveOld doneOld home low retPeek retZero peekZero retProd retLive peekProd peekLive retRow
    c atRet aHome bHome code hasToken minCenter maxCenter permanent header guide endChart leftChart cols ruler
  let closePaid:=Classical.choose measured
  have spec:=Classical.choose_spec measured
  let total:=3+(s+1+(closePaid+1))
  let out:=run S c total
  have fields:=spec.2
  let packed : TexActualOuterPositiveClosingPhasePacketMaterial S P source coins arena s origin D0
      c virt ord co cur lat output (Fin.castSucc (texActualEpochStaticBankModeMaterial DG DG.entry)) readA
      (fun w=>rulerLowBit (unitRulerBits (master w))) (fun w=>rulerHighBit (unitRulerBits (master w))) bToken bFirst bLast:={
    closePaid:=closePaid
    paid:=total
    closeBound:=spec.1
    paidShape:=rfl
    finish:=out
    finishEq:=rfl
    mode:=fields.1
    headA:=fields.2.1
    headB:=fields.2.2.1
    permanent:=fields.2.2.2.1
    master:=fields.2.2.2.2.1
    header:=fields.2.2.2.2.2.1
    actualWork:=fields.2.2.2.2.2.2.1
    visits:=fields.2.2.2.2.2.2.2.2
  }
  exact ⟨packed⟩

end TwoTapes.Physical.Preparation
