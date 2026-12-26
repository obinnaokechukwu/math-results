module
public import TwoTapes.Physical
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Discrete physical one-cell head motion cannot skip an address
between the actual starting read and a strictly later reached
right position. The witness is a genuine scanned prefix. -/
theorem texRefinedPhysicalWalkVisitsBelowFinal (head : Nat→Int)
    (one : ∀ t,head (t+1)≤head t+1) (t : Nat) (z : Int)
    (low : head 0≤z) (high : z<head t) : ∃ i<t,head i=z := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases early : z<head t
    · obtain ⟨i,hi,atZ⟩ := ih early
      exact ⟨i,by omega,atZ⟩
    · exact ⟨t,by omega,by have step:=one t; omega⟩

theorem texRefinedPhysicalRunBOne {q a b : Nat} (T : Table q a b) (seed : Configuration q a b) :
    ∀ t,(run T seed (t+1)).headB≤(run T seed t).headB+1 := by
  intro t
  let c := run T seed t
  let row := T c.state (c.tapeA c.headA) (c.tapeB c.headB)
  change c.headB+row.moveB.delta≤c.headB+1
  cases row.moveB <;> simp [Motion.delta]

theorem texRefinedPhysicalRunBMinusOne {q a b : Nat} (T : Table q a b) (seed : Configuration q a b) :
    ∀ t,(run T seed t).headB-1≤(run T seed (t+1)).headB := by
  intro t
  let c := run T seed t
  let row := T c.state (c.tapeA c.headA) (c.tapeB c.headB)
  change c.headB-1≤c.headB+row.moveB.delta
  cases row.moveB <;> simp [Motion.delta]; omega


/-- Any genuine physical row that preserves an observed B component
preserves it at every address on the counted run. -/
theorem texRefinedBObservationRunMaterial {q a b : Nat} {F : Type}
    (T : Table q a b) (c : Configuration q a b) (obs : Fin b→F)
    (row : ∀ q x y,obs (T q x y).writeB=obs y) :
    ∀ t z,obs ((run T c t).tapeB z)=obs (c.tapeB z) := by
  intro t z
  induction t with
  | zero => rfl
  | succ t ih =>
    let x := run T c t
    change obs (overwrite x.tapeB x.headB
      (T x.state (x.tapeA x.headA) (x.tapeB x.headB)).writeB z)=obs (c.tapeB z)
    by_cases hit : z=x.headB
    · rw [overwrite,ite_eq_left hit]
      exact (row x.state (x.tapeA x.headA) (x.tapeB x.headB)).trans (by rw [←hit]; exact ih)
    · rw [overwrite,ite_eq_right hit]
      exact ih

/-- Outside the actually scanned B addresses no physical write can
change even one component of the packed word. -/
theorem texRefinedUnscannedBExteriorMaterial {q a b : Nat}
    (T : Table q a b) (c : Configuration q a b) :
    ∀ t z,(∀ i<t,z≠(run T c i).headB)→(run T c t).tapeB z=c.tapeB z := by
  intro t
  induction t with
  | zero => intro z _; rfl
  | succ t ih =>
    intro z off
    let x := run T c t
    change overwrite x.tapeB x.headB
      (T x.state (x.tapeA x.headA) (x.tapeB x.headB)).writeB z=c.tapeB z
    rw [overwrite,ite_eq_right (off t (by omega))]
    exact ih z (fun i hi=>off i (by omega))

end TwoTapes.Physical.Preparation
