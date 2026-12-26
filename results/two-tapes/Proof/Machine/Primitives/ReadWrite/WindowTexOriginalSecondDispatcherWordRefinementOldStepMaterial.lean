module
public import WindowTexOriginalSecondDispatcherWordRefinement
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The exact old physical step used in the original dispatcher
prefix induction, excluding both corrected rows. -/
theorem texOriginalSecondDispatcherWordRefinementOldStepMaterial {a b : Nat}
    (stamp : Fin b→Fin b) (old : Table 116 a b) (second : Table 21 a b)
    (z : Configuration 116 a b) (p : z.state≠114) (q : z.state≠115) :
    let T := texOriginalSecondDispatcherWordRefinement stamp old second
    step T (literalSecondOldCfg z)=literalSecondOldCfg (step old z) := by
  intro T
  have row := texOriginalSecondDispatcherWordRefinementOldRow stamp old second z.state
    (z.tapeA z.headA) (z.tapeB z.headB) p q
  let r := old z.state (z.tapeA z.headA) (z.tapeB z.headB)
  have rowT : T (literalSecondOldMode z.state) (z.tapeA z.headA) (z.tapeB z.headB) =
      ⟨literalSecondOldMode r.state,r.writeA,r.writeB,r.moveA,r.moveB⟩ := row
  unfold step literalSecondOldCfg
  dsimp only
  rw [rowT]

end TwoTapes.Physical.Preparation
