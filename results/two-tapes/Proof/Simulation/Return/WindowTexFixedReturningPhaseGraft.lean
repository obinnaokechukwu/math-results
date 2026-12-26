module

public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The old entry still executes the first bank row immediately. Only a
row producing the genuine measured bank terminal routes back to the old
return reader. This keeps the producing write/motion and consumes no
extra work tick; there is no copy of the dispatcher or return stack. -/
def texFixedReturningPhaseGraft {n m a b : Nat}
    (old : Table n a b) (bank : Table m a b)
    (enter returned : Fin n) (launch done : Fin m) : Table (n+m) a b :=
  fun q x y =>
    let row := phaseSpliceTable old bank enter launch q x y
    if row.state=phaseSpliceNewMode n done then
      { row with state := phaseSpliceOldMode m returned }
    else row

theorem texFixedReturningPhaseGraftOtherOutput {n m a b : Nat}
    (old : Table n a b) (bank : Table m a b)
    (enter returned : Fin n) (launch done : Fin m)
    (q : Fin (n+m)) (x : Fin a) (y : Fin b)
    (other : (phaseSpliceTable old bank enter launch q x y).state≠phaseSpliceNewMode n done) :
    texFixedReturningPhaseGraft old bank enter returned launch done q x y =
      phaseSpliceTable old bank enter launch q x y := by
  exact ite_eq_right other

theorem texFixedReturningPhaseGraftMeasuredOutput {n m a b : Nat}
    (old : Table n a b) (bank : Table m a b)
    (enter returned : Fin n) (launch done : Fin m)
    (c : Configuration (n+m) a b)
    (actual : (step (phaseSpliceTable old bank enter launch) c).state=phaseSpliceNewMode n done) :
    step (texFixedReturningPhaseGraft old bank enter returned launch done) c =
      { step (phaseSpliceTable old bank enter launch) c with
        state := phaseSpliceOldMode m returned } := by
  let row := phaseSpliceTable old bank enter launch c.state
    (c.tapeA c.headA) (c.tapeB c.headB)
  have reached : row.state=phaseSpliceNewMode n done := actual
  have installed : texFixedReturningPhaseGraft old bank enter returned launch done c.state
      (c.tapeA c.headA) (c.tapeB c.headB) = { row with state := phaseSpliceOldMode m returned } :=
    ite_eq_left reached
  unfold step
  rw [installed]

theorem texFixedReturningPhaseGraftFirstMeasuredOutput {n m a b : Nat}
    (old : Table n a b) (bank : Table m a b)
    (enter returned : Fin n) (launch done : Fin m)
    (c : Configuration (n+m) a b) (d : Nat)
    (early : ∀ t≤d, (run (phaseSpliceTable old bank enter launch) c t).state≠phaseSpliceNewMode n done)
    (actual : (run (phaseSpliceTable old bank enter launch) c (d+1)).state=phaseSpliceNewMode n done) :
    let base := phaseSpliceTable old bank enter launch
    let R := run (texFixedReturningPhaseGraft old bank enter returned launch done) c
    (∀ t≤d, R t=run base c t) ∧
    R (d+1)={run base c (d+1) with state:=phaseSpliceOldMode m returned} := by
  intro base R
  have same (t : Nat) (ht : t≤d) : R t=run base c t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      let x := run base c t
      have other : (base x.state (x.tapeA x.headA) (x.tapeB x.headB)).state≠
          phaseSpliceNewMode n done := early (t+1) ht
      change step (texFixedReturningPhaseGraft old bank enter returned launch done) (R t)=step base x
      rw [ih (Nat.le_of_succ_le ht)]
      have row := texFixedReturningPhaseGraftOtherOutput old bank enter returned launch done
        x.state (x.tapeA x.headA) (x.tapeB x.headB) other
      unfold step
      rw [row]
  refine ⟨same,?_⟩
  change step (texFixedReturningPhaseGraft old bank enter returned launch done) (R d)=_
  rw [same d (Nat.le_refl _)]
  exact texFixedReturningPhaseGraftMeasuredOutput old bank enter returned launch done (run base c d) actual

end TwoTapes.Physical.Preparation
