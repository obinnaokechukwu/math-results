module

public import WindowTexOriginalFixedCarrierQ50BeforeQ100
public import WindowUnaryLiteralFinalQ100Chronology
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual original q100 correction changes no earlier physical
action. Expose the prefix implication without assuming a future q100
hit: the strict state exclusion from the measured fixed-carrier startup
can therefore retain the genuine q50 in the once-fixed wider child. -/
theorem texOriginalCorrectingQ100PreservesPaidOldPrefix {a b : Nat}
    (old : Table 102 a b) (tail : Table 14 a b) (seed : Configuration 102 a b)
    (paid : Nat) (quiet : ∀ t<paid,(run old seed t).state≠100) :
    let T := literalFinalQ100Table old tail
    ∀ t≤paid,run T (literalFinalPrefixCfg seed) t=
      literalFinalPrefixCfg (run old seed t) := by
  intro T t cap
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
  induction t with
  | zero => rfl
  | succ t ih =>
    change step T (run T (literalFinalPrefixCfg seed) t)=
      literalFinalPrefixCfg (step old (run old seed t))
    rw [ih (by omega)]
    exact one _ (quiet t (by omega))

end TwoTapes.Physical.Preparation
