module
public import WindowTexActualSelectedFirstReflect36Material
public import WindowTexActualProducingMappedBankReplayMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual local Reflect36 seed on its measured local
mirror endpoint is precisely the zero view of the same
globally reached physical mirror terminal. Preserve the
original left-associated seed embeddings, no new input. -/
theorem texActualReflect36SeedOnReachedViewMaterial {N a b : Nat}
    (x : Configuration N a b) (mirror : Configuration 4 a b)
    (sameA : x.tapeA=mirror.tapeA) (sameB : x.tapeB=mirror.tapeB)
    (sameHeadA : x.headA=mirror.headA) (sameHeadB : x.headB=mirror.headB) :
    phaseSpliceView (0:Fin 36) x=
      phaseSpliceOldCfg 4 (phaseSpliceOldCfg 28 (phaseSpliceOldCfg 2 (phaseSpliceView (0:Fin 2) mirror))) := by
  change (⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩ : Configuration 36 a b)=
    ⟨0,mirror.tapeA,mirror.tapeB,mirror.headA,mirror.headB⟩
  rw [sameA,sameB,sameHeadA,sameHeadB]

/-- Actual measured write-bank endpoint and paid ownership
transfer through true producing-row positive-time replay.
Unlike the read-only mirror approach Reflect writes its
actual local data and cap; no tape equality to the entering
configuration is assumed or claimed. -/
theorem texActualProducingReflectPhysicalEndMaterial {N a b : Nat}
    (S : Table N a b) (D : Table 36 a b) (mode : Fin 36→Fin N)
    (x : Configuration N a b) (paid : Nat) (positive : 0<paid)
    (ownsA ownsB : Int→Prop)
    (bank : TexEpochMeasuredBankCut D (phaseSpliceView (0:Fin 36) x) paid 35 ownsA ownsB)
    (same : ∀ t<paid,run S x (t+1)=
      (let z:=run D (phaseSpliceView (0:Fin 36) x) (t+1)
       (⟨mode z.state,z.tapeA,z.tapeB,z.headA,z.headB⟩ : Configuration N a b))) :
    let y:=run D (phaseSpliceView (0:Fin 36) x) paid
    run S x paid=⟨mode 35,y.tapeA,y.tapeB,y.headA,y.headB⟩ ∧
    ∀ t≤paid,ownsA (run S x t).headA ∧ ownsB (run S x t).headB := by
  intro y
  let cfg (z : Configuration 36 a b) : Configuration N a b:=
    ⟨mode z.state,z.tapeA,z.tapeB,z.headA,z.headB⟩
  have replay (t : Nat) (ht : 0<t) (bound : t≤paid) :
      run S x t=cfg (run D (phaseSpliceView (0:Fin 36) x) t) := by
    have clock : t-1+1=t := by omega
    have h:=same (t-1) (by omega)
    rw [clock] at h
    exact h
  refine ⟨?_,?_⟩
  · rw [replay paid positive le_rfl]
    have state : y.state=35 := bank.hit
    change (⟨mode y.state,y.tapeA,y.tapeB,y.headA,y.headB⟩ : Configuration N a b)=_
    rw [state]
  · intro t ht
    by_cases zero : t=0
    · rw [zero]
      exact bank.visited 0 (Nat.zero_le _)
    · rw [replay t (Nat.pos_of_ne_zero zero) ht]
      exact bank.visited t ht

end TwoTapes.Physical.Preparation
