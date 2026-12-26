module
public import WindowTexActualEpochSentinelBankPaidMaterial
public import WindowTexActualEpochNamedBankRoutesMaterial
public import WindowTexActualEpochUnitOpenAuthorMountedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Concatenate two actually measured adjacent banks of the same
literal finite epoch controller. Both native terminal dispatch
ticks are charged exactly once. The first bank's real output
tapes and heads are the second bank's literal seed; no separate
run or output is elected. This applies to growRuler→positiveOpen,
positiveOpen→growHeader and growHeader→author, using their
authentic named routes and measured local cuts. -/
theorem texActualEpochSentinelNamedAdjacentBanksMaterial {q a b opening closing : Nat}
    (core : Table q (2*a) b) (caller : Fin b → Fin 4) (token : Fin b → Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*a) b opening closing)
    (peek rootEntry zero producerOld liveOld doneOld : Fin q)
    (home low : Fin a → Bool) (i j : Fin 8) :
    let D:=texActualEpochNamedBankMaterial q T i
    let F:=texActualEpochNamedBankMaterial q T j
    ∀ (c : Configuration D.size (2*a) b) (p r : Nat) (ownsA ownsB : Int → Prop),
    D.next=texActualEpochStaticBankModeMaterial F F.entry →
    TexEpochMeasuredBankCut D.table c p D.terminal ownsA ownsB →
    let outD:=run D.table c p
    let c2 : Configuration F.size (2*a) b:=⟨F.entry,outD.tapeA,outD.tapeB,outD.headA,outD.headB⟩
    TexEpochMeasuredBankCut F.table c2 r F.terminal ownsA ownsB →
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let S:=texActualEpochSentinelTableMaterial core caller token T peek rootEntry zero
      (phaseSpliceOldMode E producerOld) (phaseSpliceOldMode E liveOld) (phaseSpliceOldMode E doneOld) home low
    let cfgD:=fun d : Configuration D.size (2*a) b=>(⟨Fin.castSucc (texActualEpochStaticBankModeMaterial D d.state),d.tapeA,d.tapeB,d.headA,d.headB⟩ : Configuration (q+E+1) (2*a) b)
    let cfgF:=fun d : Configuration F.size (2*a) b=>(⟨Fin.castSucc (texActualEpochStaticBankModeMaterial F d.state),d.tapeA,d.tapeB,d.headA,d.headB⟩ : Configuration (q+E+1) (2*a) b)
    let R:=run S (cfgD c)
    let out:=run F.table c2 r
    (∀ t≤p,R t=cfgD (run D.table c t)) ∧
    R (p+1)=cfgF c2 ∧
    (∀ t≤r,R (p+1+t)=cfgF (run F.table c2 t)) ∧
    R (p+1+(r+1))=⟨Fin.castSucc F.next,out.tapeA,out.tapeB,out.headA,out.headB⟩ ∧
    (∀ t<p+1+(r+1),(R t).state≠texActualEpochSentinelOldModeMaterial opening closing zero) ∧
    ∀ t≤p+1+(r+1),ownsA (R t).headA ∧ ownsB (R t).headB :=by
  intro D F c p r ownsA ownsB route measureD outD c2 measureF E S cfgD cfgF R out
  obtain ⟨dAll,dAway,_dHit,dDispatch,dOwned⟩:=
    texActualEpochSentinelBankPaidMaterial core caller token T peek rootEntry zero producerOld liveOld doneOld home low
      D (texActualEpochNamedBankMemberMaterial q T i) c p ownsA ownsB measureD
  have first : R (p+1)=cfgF c2 :=by
    have actual : R (p+1)=⟨Fin.castSucc D.next,outD.tapeA,outD.tapeB,outD.headA,outD.headB⟩ :=dDispatch
    rw [actual,route]
  obtain ⟨fAll,fAway,_fHit,fDispatch,fOwned⟩:=
    texActualEpochSentinelBankPaidMaterial core caller token T peek rootEntry zero producerOld liveOld doneOld home low
      F (texActualEpochNamedBankMemberMaterial q T j) c2 r ownsA ownsB measureF
  have shift (t : Nat) : R (p+1+t)=run S (cfgF c2) t :=by
    change run S (cfgD c) (p+1+t)=_
    rw [texActualRootFreshGuideRunAddMaterial S (cfgD c) (p+1) t]
    exact congrArg (fun x=>run S x t) first
  have rowsF (t : Nat) (ht : t≤r) : R (p+1+t)=cfgF (run F.table c2 t) :=by
    rw [shift]
    exact fAll t ht
  have final : R (p+1+(r+1))=⟨Fin.castSucc F.next,out.tapeA,out.tapeB,out.headA,out.headB⟩ :=by
    rw [shift]
    exact fDispatch
  refine ⟨dAll,first,rowsF,final,?_,?_⟩
  · intro t ht
    by_cases before:t≤p
    · exact dAway t before
    · let d:=t-(p+1)
      have bound : d≤r :=by dsimp [d]; omega
      have date : t=p+1+d :=by dsimp [d]; omega
      rw [date,shift]
      exact fAway d bound
  · intro t ht
    by_cases before:t≤p+1
    · exact dOwned t before
    · let d:=t-(p+1)
      have bound : d≤r+1 :=by dsimp [d]; omega
      have date : t=p+1+d :=by dsimp [d]; omega
      rw [date,shift]
      exact fOwned d bound

end TwoTapes.Physical.Preparation
