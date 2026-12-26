module
public import WindowTexOriginalSecondDispatcherWordRefinement
public import WindowTexOriginalSecondDispatcherWordRefinementOldStepMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The chosen raw physical old run is exact through its first
real corrected cut. The lower stamp is not executed prematurely. -/
theorem texOriginalSecondDispatcherWordRefinementPrefix {a b : Nat}
    (stamp : Fin b→Fin b) (old : Table 116 a b) (second : Table 21 a b)
    (c : Configuration 116 a b) (first : Nat)
    (earlier : ∀t<first,(run old c t).state≠114 ∧ (run old c t).state≠115) :
    let T := texOriginalSecondDispatcherWordRefinement stamp old second
    ∀ t≤first,run T (literalSecondOldCfg c) t=literalSecondOldCfg (run old c t) := by
  intro T
  have one (z : Configuration 116 a b) (p : z.state≠114) (q : z.state≠115) :
      step T (literalSecondOldCfg z)=literalSecondOldCfg (step old z) := by
    exact texOriginalSecondDispatcherWordRefinementOldStepMaterial stamp old second z p q
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    change step T (run T (literalSecondOldCfg c) t)=literalSecondOldCfg (step old (run old c t))
    rw [ih (by omega)]
    exact one _ (earlier t (by omega)).1 (earlier t (by omega)).2

end TwoTapes.Physical.Preparation
