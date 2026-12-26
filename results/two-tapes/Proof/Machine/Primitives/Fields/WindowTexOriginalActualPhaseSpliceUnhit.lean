module
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact conservative old prefix when the newly installed other
branch is not visited on this actual trace. The underlying row
proof is the same original phaseSplice old-row reduction. -/
theorem texOriginalActualPhaseSpliceUnhit {n m a b : Nat}
    (old : Table n a b) (next : Table m a b) (gate : Fin n) (launch : Fin m)
    (c : Configuration n a b) (paid : Nat)
    (unhit : ∀ t<paid,(run old c t).state≠gate) :
    ∀ t≤paid,run (phaseSpliceTable old next gate launch) (phaseSpliceOldCfg m c) t=
      phaseSpliceOldCfg m (run old c t) := by
  let T := phaseSpliceTable old next gate launch
  have oldRow (q : Fin n) (x : Fin a) (y : Fin b) (other : q≠gate) :
      let row:=old q x y
      T (phaseSpliceOldMode m q) x y=
        ⟨phaseSpliceOldMode m row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    have lo : (phaseSpliceOldMode m q).val<n := q.isLt
    have idx : (⟨(phaseSpliceOldMode m q).val,lo⟩ : Fin n)=q := Fin.ext rfl
    unfold T phaseSpliceTable
    rw [dite_eq_left lo]
    dsimp only
    rw [idx,ite_eq_right other]
  have oldStep (x : Configuration n a b) (other : x.state≠gate) :
      step T (phaseSpliceOldCfg m x)=phaseSpliceOldCfg m (step old x) := by
    have row := oldRow x.state (x.tapeA x.headA) (x.tapeB x.headB) other
    dsimp only at row
    unfold step phaseSpliceOldCfg
    dsimp only
    rw [row]
  intro t ht
  induction t with
  | zero=>rfl
  | succ t ih=>
    change step T (run T (phaseSpliceOldCfg m c) t)=phaseSpliceOldCfg m (step old (run old c t))
    rw [ih (by omega)]
    exact oldStep _ (unhit t (by omega))

end TwoTapes.Physical.Preparation
