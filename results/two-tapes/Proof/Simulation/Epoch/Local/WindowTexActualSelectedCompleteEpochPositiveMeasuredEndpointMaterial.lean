module
public import WindowTexActualSelectedEpochGrowOpenSeekAuthorMeasuredMaterial
public import WindowTexActualSelectedCompleteEpochPositiveMountFromCutsMaterial
public import WindowTexActualSelectedCompleteEpochPhaseFactoryMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual complete selected positive launch, retaining one
common local paid witness and its true measured author
endpoint alongside the literal global endpoint equality.
Observer charts are deliberately kept on that same attained
local author configuration, rather than repeatedly rewriting
a giant selected global run. The separately verified exact
endpoint equality identifies their physical tapes/heads with
the actual global output. No new run, hypothesis, or weakened
physical chart is introduced. -/
theorem texActualSelectedCompleteEpochPositiveMeasuredEndpointMaterial {q perm guides base p h k g : Nat}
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
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (oldN s : Nat) (positive : 0<oldN) (entry : c.state=0) (origin : c.headA=0)
    (center : Fin k→Int) (symbol : Fin k→Int→Fin g)
    (minCenter : ∀ j,-Int.ofNat (2*oldN-1)≤center j) (maxCenter : ∀ j,center j≤Int.ofNat (2*oldN-1))
    (physical : ∀ z,(-3:Int)*Int.ofNat (2*oldN)≤z → z≤3*Int.ofNat (2*oldN) → ∀ j,
      texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c.tapeA z) j=(symbol j z,decide (z=center j)))
    (chart : ∀ i<oldN,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (c.tapeB (c.headB+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=oldN))
    (oldHeader : ∀ i,0<i → i≤s → let w:=c.tapeB (c.headB-Int.ofNat i);
      let code:=texActualRootUnaryHeaderReadMaterial hr hg w
      texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) w=true ∧
      rulerLowBit (texHeaderFlags hd code)=decide (i=s) ∧ rulerHighBit (texHeaderFlags hd code)=decide (i=1))
    (empty : s=0 → texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) (c.tapeB (c.headB-1))=false)
    (ownsA ownsB writesA writesB : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat (2*oldN)≤z → z≤3*Int.ofNat (2*oldN) → ownsA z ∧ writesA z)
    (grantB : ∀ i≤4*(2*oldN),ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i))
    (grantHeader : ∀ i≤s+1,ownsB (c.headB-Int.ofNat i))
    (writeOld : 0<s → writesB (c.headB-Int.ofNat s)) (writeNew : writesB (c.headB-Int.ofNat (s+1)))
    (callerOwn : ownsB (c.headB-Int.ofNat (s+2))) (callerWrite : writesB (c.headB-Int.ofNat (s+2))) :
    let N:=2*oldN
    let A:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)
    let gr:=texEpochRecordGuidePos hg
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last
    let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg EP EG E
    ∀ (core : Table q A B) (peek rootEntry zero producerOld liveOld doneOld : Fin q)
      (home low : Fin (TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))→Bool),
    peek≠producerOld → peek≠liveOld →
    let T:=texActualSelectedCompleteEpochPhaseFactoryMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg EP EG D E last
    let extra:=texActualEpochGlobalExtraMaterial pos.count close.count
    let H:=texChildHeaderPackedWriter hd
    let rawToken:=fun w=>H.token (unitRulerOld hr (stationarySlotOld gr w))
    let S:=texActualEpochSentinelTableMaterial core (texActualLaneGuideCallerCode gr) rawToken T peek rootEntry zero
      (phaseSpliceOldMode extra producerOld) (phaseSpliceOldMode extra liveOld) (phaseSpliceOldMode extra doneOld) home low
    let DG:=texActualEpochNamedBankMaterial q T 4
    let growSeed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 c))
    let growPaid:=(oldN+oldN)+(rulerDoubleCost oldN)+1
    let seed : Configuration (q+extra+1) A B:=⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DG growSeed.state),growSeed.tapeA,growSeed.tapeB,growSeed.headA,growSeed.headB⟩
    let R:=run S seed
    let zeroMode:=texActualEpochSentinelOldModeMaterial pos.count close.count zero
    let entryMode:=texActualEpochSentinelOldModeMaterial pos.count close.count rootEntry
    let Hopen:=texActualRootSelectedPositiveHomeReadyBankMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last
    let growTable:=texActualRootSelectedEpochGrowRulerTableMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hr hg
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
      growPaid=7*oldN+2 ∧
      seed.state=Fin.castSucc (texActualEpochStaticBankModeMaterial DG DG.entry) ∧ seed.tapeA=c.tapeA ∧ seed.tapeB=c.tapeB ∧ seed.headA=c.headA ∧ seed.headB=c.headB ∧
      out=⟨entryMode,authOut.tapeA,authOut.tapeB,authOut.headA,authOut.headB⟩ ∧
      (∀ t<paid,(R t).state≠zeroMode) ∧ (∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB) ∧
      authOut.headA=0 ∧ authOut.headB=c.headB-Int.ofNat (s+1) ∧
      (∀ i,0<i → i≤s+1 → let w:=authOut.tapeB (c.headB-Int.ofNat i);
        let code:=texActualRootUnaryHeaderReadMaterial hr hg w
        texActualSharedUnitTokenMaterial hr gr w=true ∧ rulerLowBit (texHeaderFlags hd code)=decide (i=s+1) ∧
        rulerHighBit (texHeaderFlags hd code)=decide (i=1)) ∧
      (∀ i≤4*N,let z:=c.headB+Int.ofNat i
        (∀ j,texActualSharedUnitLaneMaterial hp hd hh hr gr E (authOut.tapeB z) j=(symbol j (center j-2*Int.ofNat N+Int.ofNat i),decide (i=2*N))) ∧
        texEpochRecordLeftRead hg (authOut.tapeB z)=decide (i=0) ∧
        (∀ j : Fin (k+1),texEpochLaneGuideRead D hg (authOut.tapeB z) j=false) ∧
        texActualEpochRootRecordEndReadMaterial hd hh hr hg (authOut.tapeB z)=(if i=4*N then (1:Fin 2) else 0)) ∧
      (∀ z,texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (authOut.tapeA z)=texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c.tapeA z)) ∧
      (∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ∀ j,
        texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (authOut.tapeA z) j=decide (z=center j-2*Int.ofNat N)) ∧
      (∀ i<N,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (authOut.tapeB (c.headB+Int.ofNat i))
        rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N)) ∧
      texActualLaneGuideCallerCode gr (authOut.tapeB (authOut.headB-1))=0 ∧ rawToken (authOut.tapeB (authOut.headB-1))=false ∧
      H.first (unitRulerOld hr (stationarySlotOld gr (authOut.tapeB (authOut.headB-1))))=false ∧ H.last (unitRulerOld hr (stationarySlotOld gr (authOut.tapeB (authOut.headB-1))))=false :=by
  intro N A B gr pos close core peek rootEntry zero producerOld liveOld doneOld home low peekProd peekLive T extra H rawToken S DG growSeed growPaid seed R zeroMode entryMode Hopen growTable growOut c5 posSeed
  have measured:=texActualSelectedEpochGrowOpenSeekAuthorMeasuredMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg EP EG D E last
    c oldN s positive entry origin center symbol minCenter maxCenter physical chart oldHeader empty ownsA ownsB writesA writesB grantA grantB grantHeader writeOld writeNew callerOwn callerWrite
  have growCut:=measured.1
  have growClock:=measured.2.1
  let loadPaid:=measured.2.2.choose
  let localHome:=measured.2.2.choose_spec
  let homePaid:=localHome.choose
  have localFields:=localHome.choose_spec
  refine ⟨loadPaid,homePaid,localFields.1,localFields.2.1,?_⟩
  intro openPaid posOut seekCfg seekSeed seekPaid seekTable seekOut authSeed authTable authOut paid out
  have fields:=localFields.2.2
  have posAt:=fields.1
  have posCut:=fields.2.1
  have seekCut:=fields.2.2.1
  have authCut:=fields.2.2.2.1
  have authToken:=fields.2.2.2.2.2.2.2.2.2.2.2.1
  have mounted:=texActualSelectedCompleteEpochPositiveMountFromCutsMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg EP EG D E last
    c growPaid openPaid seekPaid ownsA ownsB growCut posAt posCut seekCut authCut authToken
    core peek rootEntry zero producerOld liveOld doneOld home low peekProd peekLive
  have growEntry : growSeed.state=DG.entry :=by
    change phaseSpliceOldMode 2 (phaseSpliceOldMode 6 (phaseSpliceOldMode 2 c.state))=0
    rw [entry]
    rfl
  have stateAt : seed.state=Fin.castSucc (texActualEpochStaticBankModeMaterial DG DG.entry) :=
    congrArg (fun x=>Fin.castSucc (texActualEpochStaticBankModeMaterial DG x)) growEntry
  refine ⟨growClock,stateAt,rfl,rfl,rfl,rfl,mounted.1,mounted.2.1,mounted.2.2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fields.2.2.2.2.1
  · exact fields.2.2.2.2.2.1
  · exact fields.2.2.2.2.2.2.1
  · exact fields.2.2.2.2.2.2.2.2.2.1
  · exact fields.2.2.2.2.2.2.2.1
  · exact fields.2.2.2.2.2.2.2.2.1
  · exact fields.2.2.2.2.2.2.2.2.2.2.1
  · exact fields.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact fields.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end TwoTapes.Physical.Preparation
