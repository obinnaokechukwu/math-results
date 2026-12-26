module
public import WindowTexActualSelectedFirstOrderReachMirrorMaterial
public import WindowTexActualProducingMappedBankReplayMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Bind the native selected mirror receipt to the actual
globally reached order endpoint. The local mirror seed is
definitionally the same physical words and heads; only the
control code is viewed at zero. No independent local run is
chosen. -/
theorem texActualSelectedMirrorBankOnReachedViewMaterial {N a b : Nat}
    (x : Configuration N a b) (order : Configuration 13 a b)
    (sameA : x.tapeA=order.tapeA) (sameB : x.tapeB=order.tapeB)
    (sameHeadA : x.headA=order.headA) (sameHeadB : x.headB=order.headB)
    (M : Table 4 a b) (paid : Nat) (endA endB : Int)
    (ownsA ownsB : Int→Prop)
    (bank : ReadOnlyBankRun M (phaseSpliceOldCfg 2 (phaseSpliceView (0:Fin 2) order)) paid 3 endA endB ownsA ownsB) :
    ReadOnlyBankRun M (phaseSpliceView (0:Fin 4) x) paid 3 endA endB ownsA ownsB := by
  have seed : phaseSpliceView (0:Fin 4) x=phaseSpliceOldCfg 2 (phaseSpliceView (0:Fin 2) order) := by
    change (⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩ : Configuration 4 a b)=
      ⟨0,order.tapeA,order.tapeB,order.headA,order.headB⟩
    rw [sameA,sameB,sameHeadA,sameHeadB]
  rw [seed]
  exact bank

/-- Exact physical endpoint and paid ownership from the
actual measured mirror receipt and actual positive-time
producing-row replay. No extra tick or inferred endpoint. -/
theorem texActualProducingMirrorPhysicalEndMaterial {N a b : Nat}
    (S : Table N a b) (M : Table 4 a b) (mode : Fin 4→Fin N)
    (x : Configuration N a b) (paid : Nat) (positive : 0<paid)
    (endA endB : Int) (ownsA ownsB : Int→Prop)
    (bank : ReadOnlyBankRun M (phaseSpliceView (0:Fin 4) x) paid 3 endA endB ownsA ownsB)
    (same : ∀ t<paid,run S x (t+1)=
      (let z:=run M (phaseSpliceView (0:Fin 4) x) (t+1)
       (⟨mode z.state,z.tapeA,z.tapeB,z.headA,z.headB⟩ : Configuration N a b))) :
    run S x paid=⟨mode 3,x.tapeA,x.tapeB,endA,endB⟩ ∧
    ∀ t≤paid,ownsA (run S x t).headA ∧ ownsB (run S x t).headB := by
  let cfg (z : Configuration 4 a b) : Configuration N a b:=
    ⟨mode z.state,z.tapeA,z.tapeB,z.headA,z.headB⟩
  have replay (t : Nat) (ht : 0<t) (bound : t≤paid) :
      run S x t=cfg (run M (phaseSpliceView (0:Fin 4) x) t) := by
    have clock : t-1+1=t := by omega
    have h:=same (t-1) (by omega)
    rw [clock] at h
    exact h
  refine ⟨?_,?_⟩
  · rw [replay paid positive le_rfl]
    exact congrArg cfg bank.2.1
  · intro t ht
    by_cases zero : t=0
    · rw [zero]
      exact bank.2.2 0 (Nat.zero_le _)
    · rw [replay t (Nat.pos_of_ne_zero zero) ht]
      exact bank.2.2 t ht

end TwoTapes.Physical.Preparation
