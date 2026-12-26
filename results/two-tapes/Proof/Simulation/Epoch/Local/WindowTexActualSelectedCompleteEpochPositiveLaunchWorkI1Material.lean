module
public import WindowTexActualSelectedCompleteEpochPositiveMeasuredEndpointMaterial
public import WindowTexActualSelectedPositiveLocalAuthorEndpointI1AndQuietMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- One actual complete selected positive opening witness,
now with exact quiet Work and original recursive I1 at the
same reached S endpoint. Retain the native compact physical
endpoint proposition as a single conjunction; the native
local-author endpoint adapter adds I1 and Work without
re-elaborating or remounting local physical charts. No
future positive root service is assumed. -/
theorem texActualSelectedCompleteEpochPositiveLaunchWorkI1Material {q perm guides base p h k g : Nat}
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
    (callerOwn : ownsB (c.headB-Int.ofNat (s+2))) (callerWrite : writesB (c.headB-Int.ofNat (s+2)))
    (scale : 2*oldN=2^(s+1)) (kPos : 0<k) (K SB epochStart ordinal cursor coin : Nat)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (sourceDate : cursor=epochStart) (clockCredit : cursor≤ordinal+1)
    (available : ∀ i<2^(s+1),∃ cmd,source (cursor+i)=some cmd)
    (frameA : ∀ z,0≤z → z<Int.ofNat (K*2^(s+1)) → ownsA z∧writesA z)
    (frameB : ∀ z,c.headB-Int.ofNat (s+1)≤z → z<c.headB-Int.ofNat (s+1)+Int.ofNat (SB*2^(s+1)) → ownsB z∧writesB z)
    (blank : Fin g) (blankWord : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase (UnitRulerB base))))) :
    let N:=2*oldN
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
    let growSeed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 c))
    let growPaid:=(oldN+oldN)+(rulerDoubleCost oldN)+1
    let seed : Configuration (q+extra+1) A B:=⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DG growSeed.state),growSeed.tapeA,growSeed.tapeB,growSeed.headA,growSeed.headB⟩
    let R:=run S seed
    let zeroMode:=texActualEpochSentinelOldModeMaterial pos.count close.count zero
    let entryMode:=texActualEpochSentinelOldModeMaterial pos.count close.count rootEntry
    let returned:=texActualEpochSentinelOldModeMaterial pos.count close.count returnedOld
    let logical : TexActualVirtualRecordMaterial k g:=⟨symbol,center⟩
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
    let wrap (x : Configuration (q+extra+1) A B):=texActualNonrootPhysicalWrap (u:=10*B^5+1) x (0:Fin 1) ordinal coin cursor latch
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
      (growPaid=7*oldN+2 ∧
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
      H.first (unitRulerOld hr (stationarySlotOld gr (authOut.tapeB (authOut.headB-1))))=false ∧ H.last (unitRulerOld hr (stationarySlotOld gr (authOut.tapeB (authOut.headB-1))))=false) ∧
      TexActualRecursiveFrameInputMaterial zeroMode entryMode high token first lastBit U V source epochStart 0 (s+1) K SB
        0 (c.headB-Int.ofNat (s+1)) out logical ordinal cursor ownsA ownsB writesA writesB ∧
      (∀ t≤paid,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap seed)=
        some (wrap (R t),texTwoTapeOriginalQuietReports R cursor ordinal 0 t)) :=by
  intro N A B gr pos close core peek rootEntry zero producerOld liveOld doneOld returnedOld home low peekProd peekLive T extra H rawToken S DG growSeed growPaid seed R zeroMode entryMode
    returned logical raw baseCodec U V read high token first lastBit put unit launch P wrap Hopen growTable growOut c5 posSeed
  have actual:=texActualSelectedCompleteEpochPositiveMeasuredEndpointMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg EP EG D E last
    c oldN s positive entry origin center symbol minCenter maxCenter physical chart oldHeader empty ownsA ownsB writesA writesB grantA grantB grantHeader writeOld writeNew callerOwn callerWrite
    core peek rootEntry zero producerOld liveOld doneOld home low peekProd peekLive
  let loadPaid:=actual.choose
  let localHome:=actual.choose_spec
  let homePaid:=localHome.choose
  have localFields:=localHome.choose_spec
  refine ⟨loadPaid,homePaid,localFields.1,localFields.2.1,?_⟩
  intro openPaid posOut seekCfg seekSeed seekPaid seekTable seekOut authSeed authTable authOut paid out
  have fields:=localFields.2.2
  have scale' : N=2^(s+1) :=scale
  have rootCols (i : Nat) (hi : i≤4*2^(s+1)) (j : Fin k) :
      texActualSharedUnitLaneMaterial hp hd hh hr gr E (authOut.tapeB (c.headB+Int.ofNat i)) j=
        (logical.data j (logical.head j-2*Int.ofNat (2^(s+1))+Int.ofNat i),decide (i=2*2^(s+1))) :=by
    rw [←scale'] at hi ⊢
    exact (fields.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi).1 j
  have rootRecordOwn (i : Nat) (hi : i≤4*2^(s+1)) : ownsB (c.headB+Int.ofNat i) :=by
    rw [←scale] at hi
    exact (grantB i hi).1
  have workI1:=texActualSelectedPositiveLocalAuthorEndpointI1AndQuietMaterial ha0 hN hw ha hA hp hB hd hh hr hg hinner E kPos zeroMode entryMode returned
    source coins epochStart (s+1) K SB ordinal cursor coin paid (Nat.succ_pos _) c.headB logical latch ownsA ownsB writesA writesB
    sourceDate clockCredit available frameA frameB rootRecordOwn blank blankWord S seed authOut
    fields.2.2.2.2.2.2.1 fields.2.2.2.2.2.2.2.2.2.1 fields.2.2.2.2.2.2.2.2.2.2.1 fields.2.2.2.2.2.2.2.1 fields.2.2.2.2.2.2.2.2.2.2.2.1 rootCols
  exact ⟨fields,workI1.1,workI1.2⟩

end TwoTapes.Physical.Preparation
