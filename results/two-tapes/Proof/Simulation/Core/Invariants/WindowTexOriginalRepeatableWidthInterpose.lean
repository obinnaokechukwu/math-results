module

public import WindowTexFixedReturningPhaseGraft
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Add exactly one resume mode. At that mode pay the original gate's
outgoing instruction without re-triggering the insertion. All original
states retain their original rows in the delegate. -/
def texOriginalRepeatableResumeDelegate {q a b : Nat}
    (old : Table q a b) (gate : Fin q) : Table (q+1) a b := fun k x y =>
  let src := if small : k.val<q then (⟨k.val,small⟩ : Fin q) else gate
  let r := old src x y
  ⟨r.state.castSucc,r.writeA,r.writeB,r.moveA,r.moveB⟩

def texOriginalRepeatableWidthInterpose {q p a b : Nat}
    (old : Table q a b) (bank : Table p a b) (gate : Fin q)
    (launch done : Fin p) : Table (q+1+p) a b :=
  texFixedReturningPhaseGraft (texOriginalRepeatableResumeDelegate old gate) bank
    gate.castSucc (Fin.last q) launch done

/-- At a genuinely reached old gate, the full measured bank writes are
retained while its producing row lands in Resume. The next paid tick
is the original outgoing gate row, on the true post-bank words and
heads. The same original control range is available immediately for a
future child, so this is not the one-use duplicate-old-bank proof. -/
theorem texOriginalRepeatableWidthInterposeAtReachedGate {q p a b : Nat}
    (old : Table q a b) (bank : Table p a b) (gate : Fin q) (launch done : Fin p)
    (here : Configuration (q+1+p) a b)
    (arrived : here.state=phaseSpliceOldMode p gate.castSucc)
    (paid : Nat) (pos : 0<paid)
    (hits : (run bank (phaseSpliceView launch here) paid).state=done)
    (before : ∀ t<paid,(run bank (phaseSpliceView launch here) t).state≠done) :
    let T := texOriginalRepeatableWidthInterpose old bank gate launch done
    let R := run T here
    let endBank := run bank (phaseSpliceView launch here) paid
    let z := step old (phaseSpliceView gate endBank)
    R paid=⟨phaseSpliceOldMode p (Fin.last q),endBank.tapeA,endBank.tapeB,endBank.headA,endBank.headB⟩ ∧
    R (paid+1)=⟨phaseSpliceOldMode p z.state.castSucc,z.tapeA,z.tapeB,z.headA,z.headB⟩ ∧
      (∀ t,0<t → t<paid →
        R t=phaseSpliceNewCfg (q+1) (run bank (phaseSpliceView launch here) t)) := by
  intro T R endBank z
  let W := texOriginalRepeatableResumeDelegate old gate
  let oldView := phaseSpliceView gate.castSucc here
  let A := phaseSpliceTable W bank gate.castSucc launch
  let Q := run A here
  have exactHere : phaseSpliceOldCfg p oldView=here := by
    change (⟨phaseSpliceOldMode p gate.castSucc,here.tapeA,here.tapeB,here.headA,here.headB⟩ :
      Configuration (q+1+p) a b)=here
    rw [← arrived]
  obtain ⟨_,after⟩ := runPhaseSpliceAtFirst W bank gate.castSucc launch oldView 0 rfl
    (fun t no => (Nat.not_lt_zero t no).elim)
  have lift (t : Nat) (positive : 0<t) : Q t=phaseSpliceNewCfg (q+1)
      (run bank (phaseSpliceView launch here) t) := by
    have h := after (t-1)
    have zero : run W oldView 0=oldView := rfl
    have view : phaseSpliceView launch oldView=phaseSpliceView launch here := rfl
    rw [Nat.zero_add,zero,view,exactHere,show t-1+1=t by omega] at h
    exact h
  have beforeOut (t : Nat) (ht : t≤paid-1) : (Q t).state≠phaseSpliceNewMode (q+1) done := by
    by_cases h : t=0
    · subst t
      change here.state≠_
      rw [arrived]
      intro bad
      have scalar := congrArg Fin.val bad
      change gate.val=q+1+done.val at scalar
      have cap := gate.isLt
      omega
    · rw [lift t (Nat.pos_of_ne_zero h)]
      intro bad
      exact before t (by omega) (Fin.ext (Nat.add_left_cancel (congrArg Fin.val bad)))
  have actual : (Q (paid-1+1)).state=phaseSpliceNewMode (q+1) done := by
    rw [show paid-1+1=paid by omega,lift paid pos]
    exact congrArg (phaseSpliceNewMode (q+1)) hits
  obtain ⟨beforeSwap,switched⟩ := texFixedReturningPhaseGraftFirstMeasuredOutput W bank gate.castSucc (Fin.last q)
    launch done here (paid-1) beforeOut actual
  have equal : R paid=⟨phaseSpliceOldMode p (Fin.last q),endBank.tapeA,endBank.tapeB,endBank.headA,endBank.headB⟩ := by
    have liftRun : run (phaseSpliceTable W bank gate.castSucc launch) here paid =
        phaseSpliceNewCfg (q+1) endBank := lift paid pos
    rw [show paid-1+1=paid by omega,liftRun] at switched
    exact switched
  refine ⟨equal,?_,?_⟩
  · let resumed := R paid
    let x := endBank.tapeA endBank.headA
    let y := endBank.tapeB endBank.headB
    let r := old gate x y
    have oldResume : A (phaseSpliceOldMode p (Fin.last q)) x y=
        ⟨phaseSpliceOldMode p r.state.castSucc,r.writeA,r.writeB,r.moveA,r.moveB⟩ := by
      have space : (phaseSpliceOldMode p (Fin.last q)).val<q+1 := Nat.lt_succ_self q
      have index : (⟨(phaseSpliceOldMode p (Fin.last q)).val,space⟩ : Fin (q+1))=Fin.last q := rfl
      have different : Fin.last q≠gate.castSucc := by
        intro bad
        have h := congrArg Fin.val bad
        change q=gate.val at h
        have cap := gate.isLt
        omega
      unfold A phaseSpliceTable
      rw [dite_eq_left space,index,ite_eq_right different]
      unfold W texOriginalRepeatableResumeDelegate
      dsimp only
      have notSmall : ¬ (Fin.last q).val<q := Nat.lt_irrefl q
      rw [dite_eq_right notSmall]
    have notDone : (A (phaseSpliceOldMode p (Fin.last q)) x y).state≠phaseSpliceNewMode (q+1) done := by
      rw [oldResume]
      intro bad
      have h := congrArg Fin.val bad
      change r.state.val=q+1+done.val at h
      have cap := r.state.isLt
      omega
    have payRow : T (phaseSpliceOldMode p (Fin.last q)) x y=
        ⟨phaseSpliceOldMode p r.state.castSucc,r.writeA,r.writeB,r.moveA,r.moveB⟩ :=
      (texFixedReturningPhaseGraftOtherOutput W bank gate.castSucc (Fin.last q)
        launch done _ _ _ notDone).trans oldResume
    change step T resumed=_
    rw [show resumed=⟨phaseSpliceOldMode p (Fin.last q),endBank.tapeA,endBank.tapeB,endBank.headA,endBank.headB⟩ from equal]
    unfold step z
    dsimp only
    rw [payRow]
    rfl
  · intro t h lt
    exact (beforeSwap t (by omega)).trans (lift t h)

end TwoTapes.Physical.Preparation
