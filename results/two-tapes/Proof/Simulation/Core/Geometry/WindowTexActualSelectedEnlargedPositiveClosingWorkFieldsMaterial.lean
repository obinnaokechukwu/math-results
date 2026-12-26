module
public import WindowTexActualSelectedCompleteEpochPositiveReturnMeasuredEndpointMaterial
public import WindowTexActualRootPositiveClosingHeaderAndGrantsMaterial
public import WindowTexActualRootPositiveClosedSemanticFieldsMaterial
public import WindowTexActualOuterQuietPhysicalPhaseFenceMaterial
public import WindowTexActualFixedOldQuietPhysicalPrefixMaterial
public import WindowTexActualOuterASelectedCountCodecMaterial
public import WindowTexOriginalActualOuterGuideCountCodec
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- From the actual attained returned root and the same actual
source-driven output/returned physical charts, the complete
selected global program executes its true quiet positive close
to the next fixed D0 home, with exact paid prefixes, no virtual
events and all physical visits. The recursive service is not
postulated as an unexplained new run: it will provide these actual
inlet fields through the genuine same-receipt adapter. -/
theorem texActualSelectedEnlargedPositiveClosingWorkFieldsMaterial {q perm guides base p h k g : Nat}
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
    let ownsA:=TexActualOuterEpochArenaWithinMaterial (origin 0) arena N
    let ownsB:=TexActualOuterEpochArenaWithinMaterial (origin 1) arena N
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
    let R:=run S c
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
    let wrap (x : Configuration (q+extra+1) A B):=texActualNonrootPhysicalWrap (u:=10*B^5+1) x virt ord co cur lat
    ∃ closePaid,closePaid≤14*N+2+k*(18*N+3)+(3*N+2) ∧
      let total:=3+(s+1+(closePaid+1))
      let out:=R total
      out.state=Fin.castSucc (texActualEpochStaticBankModeMaterial DG DG.entry) ∧
      out.headA=0 ∧ out.headB=D0 ∧
      (∀ z j,readA (out.tapeA z) j=(output.data j z,decide (z=output.head j))) ∧
      (∀ i<N,let w:=master (out.tapeB (D0+Int.ofNat i));rulerLowBit (unitRulerBits w)=decide (i=0)∧rulerHighBit (unitRulerBits w)=decide (i+1=N)) ∧
      (∀ i,0<i → i≤s → let w:=out.tapeB (D0-Int.ofNat i);bToken w=true∧bFirst w=decide (i=s)∧bLast w=decide (i=1)) ∧
      (∀ t≤total,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap c)=
        some (wrap (R t),texTwoTapeOriginalQuietReports R cur ord 0 t)) ∧
      (∀ t≤total,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
      (∀ t≤total,∀ here rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap c)=some (here,rs) →
        TexActualOuterEpochHeadFenceMaterial origin arena s here.work.header.heads) :=by
  intro N arena origin ownsA ownsB A B gr pos close T extra H rawToken core returned peek rootEntry zero producerOld liveOld doneOld home low
    retPeek retZero peekZero retProd retLive peekProd peekLive retRow c atRet aHome bHome code hasToken minCenter maxCenter readA master bToken bFirst bLast
    permanent header guide endChart leftChart cols ruler S DG R zeroMode returnedMode raw baseCodec U V read high put unit launch P wrap
  have grants:=texActualRootPositiveClosingArenaGrantsMaterial k K s D0 c.headB bHome
  let value (j : Fin k) (z : Int):= (output.data j z,decide (z=output.head j))
  have measured:=texActualSelectedCompleteEpochPositiveReturnMeasuredEndpointMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg EP EG D E last
    core returned peek rootEntry zero producerOld liveOld doneOld home low retPeek retZero peekZero retProd retLive peekProd peekLive retRow
    c s N sPos (Nat.two_pow_pos _) kPos atRet aHome code hasToken input.head value minCenter maxCenter
    (fun i hi=>⟨(header i hi).1,(header i hi).2.2⟩) guide endChart leftChart cols ownsA ownsB ownsA
    grants.1 grants.2.1 grants.2.2.1 grants.2.2.2 ruler
  let closePaid:=Classical.choose measured
  have spec:=Classical.choose_spec measured
  refine ⟨closePaid,spec.1,?_⟩
  intro total out
  have details:=spec.2
  have resultEq:=details.1
  have away:=details.2.1
  have visits:=details.2.2.1
  have localA:=details.2.2.2.1
  have localB:=details.2.2.2.2.1
  have localHeld:=details.2.2.2.2.2.1
  have localCopy:=details.2.2.2.2.2.2.2.2.1
  have localExterior:=details.2.2.2.2.2.2.2.2.2
  have mode : out.state=Fin.castSucc (texActualEpochStaticBankModeMaterial DG DG.entry):=congrArg Configuration.state resultEq
  have aAt : out.headA=0:=(congrArg Configuration.headA resultEq).trans localA
  have bAt : out.headB=D0:=by
    have same : out.headB=c.headB+Int.ofNat s:=(congrArg Configuration.headB resultEq).trans localB
    rw [bHome] at same
    omega
  have held : out.tapeB=c.tapeB:=(congrArg Configuration.tapeB resultEq).trans localHeld
  have copied (j : Fin k) (i : Nat) (hi : i≤4*N) :
      let z:=input.head j-2*Int.ofNat N+Int.ofNat i;
      readA (out.tapeA z) j=(output.data j z,decide (z=output.head j)):=by
    intro z
    exact (congrArg (fun tape : Int→Fin A=>readA (tape z) j) (congrArg Configuration.tapeA resultEq)).trans (localCopy j i hi)
  have exterior (j : Fin k) (z : Int) (outside : z<input.head j-2*Int.ofNat N ∨ input.head j-2*Int.ofNat N+Int.ofNat (4*N)<z) :
      readA (out.tapeA z) j=readA (c.tapeA z) j:=
    (congrArg (fun tape : Int→Fin A=>readA (tape z) j) (congrArg Configuration.tapeA resultEq)).trans (localExterior j z outside)
  have homeEq : D0=c.headB+Int.ofNat s:=by rw [bHome]; omega
  have semantic:=texActualRootPositiveClosedSemanticFieldsMaterial source s date sPos c.headB D0 homeEq input output reports actualVirtual
    readA (fun w=>rulerLowBit (unitRulerBits (master w))) (fun w=>rulerHighBit (unitRulerBits (master w))) bToken bFirst bLast
    c.tapeA out.tapeA c.tapeB out.tapeB permanent copied exterior held ruler header
  have work:=texActualFixedOldQuietPhysicalPrefixMaterial S zeroMode returnedMode launch high unit virt c source coins ord co cur total lat away
  have workFence:=texActualOuterQuietPhysicalPhaseFenceMaterial P source coins arena s total origin R virt ord co cur lat (wrap c) visits work
  exact ⟨mode,aAt,bAt,semantic.1,semantic.2.1,semantic.2.2.1,work,visits,workFence.2.2⟩

end TwoTapes.Physical.Preparation
