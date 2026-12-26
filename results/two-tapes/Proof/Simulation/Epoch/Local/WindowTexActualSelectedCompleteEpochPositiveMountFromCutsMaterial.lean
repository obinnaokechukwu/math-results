module
public import WindowTexActualEpochPositiveFourBanksLaunchMaterial
public import WindowTexActualSelectedCompleteEpochPhaseFactoryMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Local-width interface to the actual selected four-bank
global launch. The local grow/open/seek/author cuts use their
literal field tables in the same T and the actual preceding
output configuration. The actual positive opener may use a
locally authored state whose measured equality identifies its
named entry. No large selected-machine dependent cast is needed. -/
theorem texActualEpochPositiveLaunchLocalWidthCutsMaterial {q a b opening closing : Nat}
    (core : Table q (2*a) b) (caller : Fin b → Fin 4) (token : Fin b → Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*a) b opening closing)
    (peek rootEntry zero producerOld liveOld doneOld : Fin q) (home low : Fin a → Bool)
    (peekProd : peek≠producerOld) (peekLive : peek≠liveOld)
    (growSeed : Configuration 12 (2*a) b) (growPaid openPaid seekPaid : Nat)
    (posState : Fin opening) (posAt : posState=T.positiveOpenEntry)
    (ownsA ownsB : Int→Prop) :
    let growOut:=run T.growRuler growSeed growPaid
    let posSeed : Configuration opening (2*a) b:=⟨posState,growOut.tapeA,growOut.tapeB,growOut.headA,growOut.headB⟩
    let posOut:=run T.positiveOpen posSeed openPaid
    let seekSeed : Configuration 4 (2*a) b:=⟨0,posOut.tapeA,posOut.tapeB,posOut.headA,posOut.headB⟩
    let seekOut:=run T.growHeader seekSeed seekPaid
    let authSeed : Configuration 3 (2*a) b:=⟨0,seekOut.tapeA,seekOut.tapeB,seekOut.headA,seekOut.headB⟩
    let authOut:=run T.author authSeed 2
    TexEpochMeasuredBankCut T.growRuler growSeed growPaid 11 ownsA ownsB →
    TexEpochMeasuredBankCut T.positiveOpen posSeed openPaid T.positiveOpenExit ownsA ownsB →
    TexEpochMeasuredBankCut T.growHeader seekSeed seekPaid 3 ownsA ownsB →
    TexEpochMeasuredBankCut T.author authSeed 2 2 ownsA ownsB →
    token (authOut.tapeB authOut.headB)=true →
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let S:=texActualEpochSentinelTableMaterial core caller token T peek rootEntry zero
      (phaseSpliceOldMode E producerOld) (phaseSpliceOldMode E liveOld) (phaseSpliceOldMode E doneOld) home low
    let DG:=texActualEpochNamedBankMaterial q T 4
    let seed : Configuration (q+E+1) (2*a) b:=⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DG growSeed.state),growSeed.tapeA,growSeed.tapeB,growSeed.headA,growSeed.headB⟩
    let R:=run S seed
    let paid:=growPaid+1+(openPaid+1)+(seekPaid+1+(2+1))+1
    let out:=R paid
    out=⟨texActualEpochSentinelOldModeMaterial opening closing rootEntry,authOut.tapeA,authOut.tapeB,authOut.headA,authOut.headB⟩ ∧
    (∀ t<paid,(R t).state≠texActualEpochSentinelOldModeMaterial opening closing zero) ∧
    ∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB :=by
  subst posState
  intro growOut posSeed posOut seekSeed seekOut authSeed authOut growCut posCut seekCut authCut tokenAt E S DG seed R paid out
  have mounted:=texActualEpochPositiveFourBanksLaunchMaterial core caller token T peek rootEntry zero producerOld liveOld doneOld home low
    peekProd peekLive growSeed growPaid openPaid seekPaid ownsA ownsB growCut posCut seekCut authCut tokenAt
  exact mounted.2.2

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Selected literal complete phase factory, narrowly mounted
from its actual local four-bank cut data. All cut tables and
preceding physical seed fields are explicit selected original
definitions. The separate local producer supplies the actual
measurements; no observer or existential theorem is unfolded
inside this static mount. -/
theorem texActualSelectedCompleteEpochPositiveMountFromCutsMaterial {q perm guides base p h k g : Nat}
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
    (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool)) (last : Fin k) :
    let A:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)
    let gr:=texEpochRecordGuidePos hg
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last
    let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg EP EG E
    let T:=texActualSelectedCompleteEpochPhaseFactoryMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg EP EG D E last
    let G:=texActualRootSelectedEpochGrowRulerTableMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hr hg
    let Hopen:=texActualRootSelectedPositiveHomeReadyBankMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last
    let seek:=texActualRootHeaderSeekLaunchTableMaterial (a:=A) (texActualRootSelectedHeaderWriterMaterial hd hr hg)
    let author:=texActualEpochRootCallerAuthorTableMaterial (a:=A) hd hr gr
    ∀ (c : Configuration 2 A B) (growPaid openPaid seekPaid : Nat) (ownsA ownsB : Int→Prop),
    let growSeed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 c))
    let growOut:=run G growSeed growPaid
    let c5 : Configuration 5 A B:=⟨0,growOut.tapeA,growOut.tapeB,growOut.headA,growOut.headB⟩
    let posSeed:=phaseSpliceOldCfg Hopen.count c5
    let posOut:=run pos.table posSeed openPaid
    let seekCfg : Configuration 2 A B:=⟨0,posOut.tapeA,posOut.tapeB,posOut.headA,posOut.headB⟩
    let seekSeed:=phaseSpliceOldCfg 2 seekCfg
    let seekOut:=run seek seekSeed seekPaid
    let authSeed : Configuration 3 A B:=⟨0,seekOut.tapeA,seekOut.tapeB,seekOut.headA,seekOut.headB⟩
    let authOut:=run author authSeed 2
    let H:=texChildHeaderPackedWriter hd
    let token:=fun w=>H.token (unitRulerOld hr (stationarySlotOld gr w))
    TexEpochMeasuredBankCut G growSeed growPaid 11 ownsA ownsB →
    posSeed.state=pos.entry → TexEpochMeasuredBankCut pos.table posSeed openPaid pos.stop ownsA ownsB →
    TexEpochMeasuredBankCut seek seekSeed seekPaid 3 ownsA ownsB →
    TexEpochMeasuredBankCut author authSeed 2 2 ownsA ownsB →
    token (authOut.tapeB authOut.headB)=true →
    ∀ (core : Table q A B) (peek rootEntry zero producerOld liveOld doneOld : Fin q)
      (home low : Fin (TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))→Bool),
    peek≠producerOld → peek≠liveOld →
    let extra:=texActualEpochGlobalExtraMaterial pos.count close.count
    let S:=texActualEpochSentinelTableMaterial core (texActualLaneGuideCallerCode gr) token T peek rootEntry zero
      (phaseSpliceOldMode extra producerOld) (phaseSpliceOldMode extra liveOld) (phaseSpliceOldMode extra doneOld) home low
    let DG:=texActualEpochNamedBankMaterial q T 4
    let seed : Configuration (q+extra+1) A B:=⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DG growSeed.state),growSeed.tapeA,growSeed.tapeB,growSeed.headA,growSeed.headB⟩
    let R:=run S seed
    let paid:=growPaid+1+(openPaid+1)+(seekPaid+1+(2+1))+1
    let out:=R paid
    out=⟨texActualEpochSentinelOldModeMaterial pos.count close.count rootEntry,authOut.tapeA,authOut.tapeB,authOut.headA,authOut.headB⟩ ∧
    (∀ t<paid,(R t).state≠texActualEpochSentinelOldModeMaterial pos.count close.count zero) ∧
    ∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB :=by
  intro A B gr pos close T G Hopen seek author c growPaid openPaid seekPaid ownsA ownsB growSeed growOut c5 posSeed posOut seekCfg seekSeed seekOut authSeed authOut H token
    growCut posAt posCut seekCut authCut tokenAt core peek rootEntry zero producerOld liveOld doneOld home low peekProd peekLive extra S DG seed R paid out
  exact texActualEpochPositiveLaunchLocalWidthCutsMaterial core (texActualLaneGuideCallerCode gr) token T peek rootEntry zero producerOld liveOld doneOld home low
    peekProd peekLive growSeed growPaid openPaid seekPaid posSeed.state posAt ownsA ownsB growCut posCut seekCut authCut tokenAt

end TwoTapes.Physical.Preparation
