module

public import WindowTexOriginalRepeatablePostWidthRunMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact prefix on the installed repeatable host. Its original-state rows
are physically unchanged before the designated strict first gate; no
future bank outcome or original terminal hit is assumed. -/
theorem texOriginalRepeatableInterposeBeforeFirstGate {q p a b : Nat}
    (old : Table q a b) (bank : Table p a b) (gate : Fin q) (launch done : Fin p)
    (seed : Configuration q a b) (first : Nat)
    (safe : ∀ t<first,(run old seed t).state≠gate) :
    ∀ t≤first,
      run (texOriginalRepeatableWidthInterpose old bank gate launch done)
        (texWidthRepeatableOldView (p:=p) seed) t=
      texWidthRepeatableOldView (p:=p) (run old seed t) := by
  let W := texOriginalRepeatableResumeDelegate old gate
  let T := texOriginalRepeatableWidthInterpose old bank gate launch done
  let A := phaseSpliceTable W bank gate.castSucc launch
  have stepSame (x : Configuration q a b) (quiet : x.state≠gate) :
      step T (texWidthRepeatableOldView (p:=p) x)=texWidthRepeatableOldView (p:=p) (step old x) := by
    let r := old x.state (x.tapeA x.headA) (x.tapeB x.headB)
    have space : (phaseSpliceOldMode p x.state.castSucc).val<q+1 :=
      Nat.lt_succ_of_lt x.state.isLt
    have index :
        (⟨(phaseSpliceOldMode p x.state.castSucc).val,space⟩ : Fin (q+1))=x.state.castSucc := rfl
    have stay : x.state.castSucc≠gate.castSucc := by
      intro eq
      apply quiet
      exact Fin.ext (congrArg (fun z : Fin (q+1)=>z.val) eq)
    have lift : A (phaseSpliceOldMode p x.state.castSucc) (x.tapeA x.headA) (x.tapeB x.headB)=
        ⟨phaseSpliceOldMode p r.state.castSucc,r.writeA,r.writeB,r.moveA,r.moveB⟩ := by
      unfold A phaseSpliceTable
      rw [dite_eq_left space,index,ite_eq_right stay]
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
  intro t cap
  induction t with
  | zero => rfl
  | succ t ih =>
    change step T (run T (texWidthRepeatableOldView (p:=p) seed) t)=
      texWidthRepeatableOldView (p:=p) (step old (run old seed t))
    rw [ih (by omega)]
    exact stepSame _ (safe t (by omega))

end TwoTapes.Physical.Preparation
