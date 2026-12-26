module

public import WindowTexOriginalRepeatableWidthInterpose
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texWidthRepeatableOldView {q p a b : Nat}
    (x : Configuration q a b) : Configuration (q+1+p) a b :=
  ⟨phaseSpliceOldMode p x.state.castSucc,x.tapeA,x.tapeB,x.headA,x.headB⟩

/-- Replay the paid old suffix on the same repeatable controller after
either original corrected branch. For every subsequent old upper state
the actual row is the exact original physical instruction. -/
theorem texOriginalRepeatablePostWidthRun {q p a b : Nat}
    (old : Table q a b) (bank : Table p a b) (gate : Fin q) (launch done : Fin p)
    (lower : Nat) (gateBelow : gate.val<lower)
    (closed : ∀ k x y,lower≤(k : Fin q).val → lower≤(old k x y).state.val)
    (seed : Configuration q a b) (entered : lower≤seed.state.val) (t : Nat) :
    run (texOriginalRepeatableWidthInterpose old bank gate launch done) (texWidthRepeatableOldView (p:=p) seed) t=
      texWidthRepeatableOldView (p:=p) (run old seed t) := by
  let W := texOriginalRepeatableResumeDelegate old gate
  let T := texOriginalRepeatableWidthInterpose old bank gate launch done
  let A := phaseSpliceTable W bank gate.castSucc launch
  have region (j : Nat) : lower≤(run old seed j).state.val := by
    induction j with
    | zero => exact entered
    | succ j ih =>
      let x := run old seed j
      exact closed x.state (x.tapeA x.headA) (x.tapeB x.headB) ih
  have one (x : Configuration q a b) (safe : lower≤x.state.val) :
      step T (texWidthRepeatableOldView (p:=p) x)=texWidthRepeatableOldView (p:=p) (step old x) := by
    let r := old x.state (x.tapeA x.headA) (x.tapeB x.headB)
    have space : (phaseSpliceOldMode p x.state.castSucc).val<q+1 :=
      Nat.lt_succ_of_lt x.state.isLt
    have index :
        (⟨(phaseSpliceOldMode p x.state.castSucc).val,space⟩ : Fin (q+1))=x.state.castSucc := rfl
    have stays : x.state.castSucc≠gate.castSucc := by
      intro eq
      have scalar := congrArg Fin.val eq
      change x.state.val=gate.val at scalar
      omega
    have lift : A (phaseSpliceOldMode p x.state.castSucc) (x.tapeA x.headA) (x.tapeB x.headB)=
        ⟨phaseSpliceOldMode p r.state.castSucc,r.writeA,r.writeB,r.moveA,r.moveB⟩ := by
      unfold A phaseSpliceTable
      rw [dite_eq_left space,index,ite_eq_right stays]
      unfold W texOriginalRepeatableResumeDelegate
      dsimp only
      have val : x.state.castSucc.val<q := x.state.isLt
      rw [dite_eq_left val]
      have oldIndex : (⟨x.state.castSucc.val,val⟩ : Fin q)=x.state := Fin.ext rfl
      rw [oldIndex]
    have other : (A (phaseSpliceOldMode p x.state.castSucc) (x.tapeA x.headA) (x.tapeB x.headB)).state≠
        phaseSpliceNewMode (q+1) done := by
      rw [lift]
      intro bad
      have state := congrArg Fin.val bad
      change r.state.val=q+1+done.val at state
      have lim := r.state.isLt
      omega
    have row : T (phaseSpliceOldMode p x.state.castSucc) (x.tapeA x.headA) (x.tapeB x.headB)=
        ⟨phaseSpliceOldMode p r.state.castSucc,r.writeA,r.writeB,r.moveA,r.moveB⟩ :=
      (texFixedReturningPhaseGraftOtherOutput W bank gate.castSucc (Fin.last q) launch done
      (phaseSpliceOldMode p x.state.castSucc) (x.tapeA x.headA) (x.tapeB x.headB) other).trans lift
    unfold step texWidthRepeatableOldView
    dsimp only
    rw [row]
  induction t with
  | zero => rfl
  | succ t ih =>
    change step T (run T (texWidthRepeatableOldView (p:=p) seed) t)=
      texWidthRepeatableOldView (p:=p) (step old (run old seed t))
    rw [ih]
    exact one _ (region t)

end TwoTapes.Physical.Preparation
