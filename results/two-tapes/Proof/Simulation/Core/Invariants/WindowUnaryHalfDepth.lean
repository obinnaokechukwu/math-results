module

public import WindowUnaryHalfCount
import WindowUnaryConsumedBudget

@[expose] public section

namespace TwoTapes.Physical.Preparation

/-- Number of successful abstract half passes. The extra physical
pass on a singleton is used to observe that none was retained. -/
def unaryHalvingDepth (n : Nat) : Nat :=
  if ok : 2≤n then unaryHalvingDepth (n/2)+1 else 0
termination_by n
decreasing_by omega

theorem unaryHalvingDepthDyadic (n : Nat) (positive : 0<n) :
    2^(unaryHalvingDepth n)≤n ∧ n<2^(unaryHalvingDepth n+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [unaryHalvingDepth]
    by_cases enough : 2≤n
    · simp only [dite_eq_left enough]
      have halfPos : 0<n/2 := by omega
      have halfLess : n/2<n := by omega
      obtain ⟨a,b⟩ := ih (n/2) halfLess halfPos
      rw [Nat.pow_succ,Nat.pow_succ]
      omega
    · simp only [dite_eq_right enough]
      have one : n=1 := by omega
      subst n
      decide

def unaryShortScale (s : Nat) : Nat := unaryHalvingDepth s/5

theorem unaryShortScaleLeavesPositive (s : Nat) (positive : 0<s) :
    0<s-unaryShortScale s := by
  have small (n : Nat) : n≤2^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ]
      have pos := Nat.two_pow_pos n
      omega
  have depth : unaryHalvingDepth s≤s :=
    Nat.le_trans (small _) (unaryHalvingDepthDyadic s positive).1
  unfold unaryShortScale
  omega

/-- Explicit count-phase allowance only; this is not a statement
that all those passes have been executed in a single run. -/
theorem unaryHalvingDepthClock (s : Nat) (positive : 0<s) :
    2*s*(unaryHalvingDepth s+1)≤12*2^s := by
  have small (n : Nat) : n≤2^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ]
      have pos := Nat.two_pow_pos n
      omega
  have dep := Nat.le_trans (small (unaryHalvingDepth s)) (unaryHalvingDepthDyadic s positive).1
  have prod : 2*s*(unaryHalvingDepth s+1)≤2*s*(s+1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right dep 1)
  have coarse : s*s+5*s≤6*2^s := by
    rw [← unaryCountOverheadFormula s]
    exact unaryCountOverheadBound s
  have algebra : 2*s*(s+1)=2*(s*s)+2*s := by
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  rw [algebra] at prod
  omega

end TwoTapes.Physical.Preparation
