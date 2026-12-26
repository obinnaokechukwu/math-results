module
public import WindowTexActualFirstReturnCue79Material
public import WindowTexActualLateProjectedRowRunCustodyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual cap-prefix field custody extends through its same real
paid handoff into the literal cue67 row-custody bank. Uses the actual
first cap stop and the actual original seed, not an independent tail
run or extra tick. -/
theorem texActualFirstReturnCue79MeasuredPrefixObserverMaterial {a b:Nat}{alpha beta:Type}
    (cap:Table 12 a b) (tail:Table 67 a b) (seed:Configuration 12 a b)
    (capPaid tailPaid:Nat) (Aobs:Fin a → alpha) (Bobs:Fin b → beta)
    (early:∀ t<capPaid,(run cap seed t).state≠phaseSpliceNewMode (3+2) (phaseSpliceNewMode (2+2) (2:Fin 3)))
    (hit:(run cap seed capPaid).state=phaseSpliceNewMode (3+2) (phaseSpliceNewMode (2+2) (2:Fin 3)))
    (capHeld:∀ t≤capPaid,(∀ z,Aobs ((run cap seed t).tapeA z)=Aobs (seed.tapeA z)) ∧
      ∀ z,Bobs ((run cap seed t).tapeB z)=Bobs (seed.tapeB z))
    (tailRows:∀ q x y,Aobs (tail q x y).writeA=Aobs x ∧ Bobs (tail q x y).writeB=Bobs y) :
    let T:=phaseSpliceTable cap tail (phaseSpliceNewMode (3+2) (phaseSpliceNewMode (2+2) (2:Fin 3))) (0:Fin 67)
    let R:=run T (phaseSpliceOldCfg 67 seed)
    ∀ t≤capPaid+tailPaid,(∀ z,Aobs ((R t).tapeA z)=Aobs (seed.tapeA z)) ∧
      ∀ z,Bobs ((R t).tapeB z)=Bobs (seed.tapeB z) :=by
  intro T R t ht
  have runEq:=runPhaseSpliceAtFirst cap tail
    (phaseSpliceNewMode (3+2) (phaseSpliceNewMode (2+2) (2:Fin 3))) (0:Fin 67) seed capPaid hit early
  by_cases before:t≤capPaid
  · have h:R t=phaseSpliceOldCfg 67 (run cap seed t):=runEq.1 t before
    rw [h]
    exact capHeld t before
  · let j:=t-capPaid
    have jp:0<j:=by dsimp [j]; omega
    have date:capPaid+j=t:=by dsimp [j]; omega
    let mid:=phaseSpliceView (0:Fin 67) (run cap seed capPaid)
    have h:=runEq.2 (j-1)
    rw [show j-1+1=j by omega] at h
    have eq:R t=phaseSpliceNewCfg 12 (run tail mid j):=by rw [←date]; exact h
    rw [eq]
    have hold:=texActualLateProjectedRowRunCustodyMaterial tail Aobs Bobs tailRows mid j
    exact ⟨fun z=>(hold.1 z).trans ((capHeld capPaid le_rfl).1 z),
      fun z=>(hold.2 z).trans ((capHeld capPaid le_rfl).2 z)⟩

end TwoTapes.Physical.Preparation
