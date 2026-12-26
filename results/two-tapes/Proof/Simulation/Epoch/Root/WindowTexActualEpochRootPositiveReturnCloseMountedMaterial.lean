module
public import WindowTexActualEpochRootPositiveReturnSelectorMaterial
public import WindowTexActualEpochSentinelNamedAdjacentBanksMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual three returned-root selector ticks followed by the
local forward-header and positive-close banks. Each physical
terminal dispatch is paid exactly once; the close starts on the
actual forward-header output. The endpoint is the same chosen
controller's named growRuler entry. No physical recurrence or
existence of the supplied measured cuts is assumed by this lemma. -/
theorem texActualEpochRootPositiveReturnCloseMountedMaterial {q a b opening closing : Nat}
    (core : Table q (2*a) b) (caller : Fin b → Fin 4) (token : Fin b → Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*a) b opening closing)
    (returned peek rootEntry zero producerOld liveOld doneOld : Fin q) (home low : Fin a → Bool)
    (retPeek : returned≠peek) (retZero : returned≠zero) (peekZero : peek≠zero)
    (retProd : returned≠producerOld) (retLive : returned≠liveOld)
    (peekProd : peek≠producerOld) (peekLive : peek≠liveOld)
    (retRow : ∀ x y,core returned x y=⟨peek,x,y,.stay,.left⟩)
    (c : Configuration (q+texActualEpochGlobalExtraMaterial opening closing+1) (2*a) b)
    (atRet : c.state=texActualEpochSentinelOldModeMaterial opening closing returned)
    (code : caller (c.tapeB (c.headB-1))=0) (hasToken : token (c.tapeB c.headB)=true)
    (ownsA ownsB : Int → Prop) (park : ownsA c.headA) (right : ownsB c.headB) (left : ownsB (c.headB-1))
    (forwardPaid closePaid : Nat) :
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let S:=texActualEpochSentinelTableMaterial core caller token T peek rootEntry zero
      (phaseSpliceOldMode E producerOld) (phaseSpliceOldMode E liveOld) (phaseSpliceOldMode E doneOld) home low
    let lift:=@texActualEpochSentinelOldModeMaterial q opening closing
    let DF:=texActualEpochNamedBankMaterial q T 6
    let DC:=texActualEpochNamedBankMaterial q T 3
    let DG:=texActualEpochNamedBankMaterial q T 4
    let seed : Configuration DF.size (2*a) b:=⟨DF.entry,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let cfgF:=fun d : Configuration DF.size (2*a) b=>
      (⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DF d.state),d.tapeA,d.tapeB,d.headA,d.headB⟩ : Configuration (q+E+1) (2*a) b)
    let cfgC:=fun d : Configuration DC.size (2*a) b=>
      (⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DC d.state),d.tapeA,d.tapeB,d.headA,d.headB⟩ : Configuration (q+E+1) (2*a) b)
    TexEpochMeasuredBankCut DF.table seed forwardPaid DF.terminal ownsA ownsB →
    let forwardOut:=run DF.table seed forwardPaid
    let closeSeed : Configuration DC.size (2*a) b:=⟨DC.entry,forwardOut.tapeA,forwardOut.tapeB,forwardOut.headA,forwardOut.headB⟩
    TexEpochMeasuredBankCut DC.table closeSeed closePaid DC.terminal ownsA ownsB →
    let closeOut:=run DC.table closeSeed closePaid
    let R:=run S c
    let paid:=3+(forwardPaid+1+(closePaid+1))
    R 3=cfgF seed ∧
    (∀ t≤forwardPaid,R (3+t)=cfgF (run DF.table seed t)) ∧
    R (3+(forwardPaid+1))=cfgC closeSeed ∧
    (∀ t≤closePaid,R (3+(forwardPaid+1+t))=cfgC (run DC.table closeSeed t)) ∧
    R paid=⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DG DG.entry),closeOut.tapeA,closeOut.tapeB,closeOut.headA,closeOut.headB⟩ ∧
    (∀ t<paid,(R t).state≠lift zero) ∧
    ∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB :=by
  intro E S lift DF DC DG seed cfgF cfgC forwardCut forwardOut closeSeed closeCut closeOut R paid
  obtain ⟨_one,_two,three,away,visits⟩:=
    texActualEpochRootPositiveReturnSelectorMaterial core caller token T returned peek rootEntry zero producerOld liveOld doneOld home low
      retPeek retZero peekZero retProd retLive peekProd peekLive retRow c atRet code hasToken ownsA ownsB park right left
  have first : R 3=cfgF seed :=by
    have row : R 3=⟨Fin.castSucc (texActualEpochGlobalHeaderForwardModeMaterial q opening closing),c.tapeA,c.tapeB,c.headA,c.headB⟩ :=three
    rw [row]
    rfl
  have routes:=texActualEpochNamedBankRoutesMaterial q T
  have forwardNext : DF.next=texActualEpochStaticBankModeMaterial DC DC.entry :=routes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have closeNext : DC.next=texActualEpochStaticBankModeMaterial DG DG.entry :=routes.2.2.2.2.2.2.2.2.2.2.2.1
  have banks:=texActualEpochSentinelNamedAdjacentBanksMaterial core caller token T peek rootEntry zero producerOld liveOld doneOld home low
    6 3 seed forwardPaid closePaid ownsA ownsB forwardNext forwardCut closeCut
  have shift (t : Nat) : R (3+t)=run S (cfgF seed) t :=by
    change run S c (3+t)=_
    rw [texActualRootFreshGuideRunAddMaterial S c 3 t]
    exact congrArg (fun x=>run S x t) first
  refine ⟨first,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    rw [shift]
    exact banks.1 t ht
  · rw [shift]
    exact banks.2.1
  · intro t ht
    rw [shift]
    exact banks.2.2.1 t ht
  · change R (3+(forwardPaid+1+(closePaid+1)))=_
    rw [shift]
    have final : run S (cfgF seed) (forwardPaid+1+(closePaid+1))=
        ⟨Fin.castSucc DC.next,closeOut.tapeA,closeOut.tapeB,closeOut.headA,closeOut.headB⟩ :=banks.2.2.2.1
    rw [final,closeNext]
  · intro t ht
    by_cases early:t<3
    · exact away t early
    · let d:=t-3
      have bound : d<forwardPaid+1+(closePaid+1) :=by dsimp [d,paid] at *; omega
      have date : t=3+d :=by dsimp [d]; omega
      rw [date,shift]
      exact banks.2.2.2.2.1 d bound
  · intro t ht
    by_cases early:t≤3
    · exact visits t early
    · let d:=t-3
      have bound : d≤forwardPaid+1+(closePaid+1) :=by dsimp [d,paid] at *; omega
      have date : t=3+d :=by dsimp [d]; omega
      rw [date,shift]
      exact banks.2.2.2.2.2 d bound

end TwoTapes.Physical.Preparation
