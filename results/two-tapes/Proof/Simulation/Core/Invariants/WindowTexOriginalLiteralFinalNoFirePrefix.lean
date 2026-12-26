module
public import WindowUnaryLiteralFinalQ100Chronology
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual conservative prefix of the literal final-q100 controller,
without a premise that its eventual q100 is already reached. -/
theorem texOriginalLiteralFinalNoFirePrefix {a b : Nat}
    (old : Table 102 a b) (tail : Table 14 a b)
    (c : Configuration 102 a b) (stop : Nat)
    (earlier : ∀ t<stop,(run old c t).state≠100) :
    ∀ t≤stop,run (literalFinalQ100Table old tail) (literalFinalPrefixCfg c) t=
      literalFinalPrefixCfg (run old c t) := by
  let T := literalFinalQ100Table old tail
  have one (z : Configuration 102 a b) (safe : z.state≠100) :
      step T (literalFinalPrefixCfg z)=literalFinalPrefixCfg (step old z) := by
    have neq : literalFinalPrefixMode z.state≠100 := by
      intro eq
      exact safe (Fin.ext (congrArg (fun u : Fin 116 => u.val) eq))
    have ready : (literalFinalPrefixMode z.state).val<102 := z.state.isLt
    have repack : (⟨(literalFinalPrefixMode z.state).val,ready⟩ : Fin 102)=z.state := rfl
    have row : T (literalFinalPrefixMode z.state) (z.tapeA z.headA) (z.tapeB z.headB)=
        let r₀ := old z.state (z.tapeA z.headA) (z.tapeB z.headB)
        ⟨literalFinalPrefixMode r₀.state,r₀.writeA,r₀.writeB,r₀.moveA,r₀.moveB⟩ := by
      unfold T literalFinalQ100Table
      rw [ite_eq_right neq,dite_eq_left ready,repack]
    unfold step literalFinalPrefixCfg
    dsimp only
    rw [row]
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    change step T (run T (literalFinalPrefixCfg c) t)=literalFinalPrefixCfg (step old (run old c t))
    rw [ih (by omega)]
    exact one _ (earlier t (by omega))

end TwoTapes.Physical.Preparation
