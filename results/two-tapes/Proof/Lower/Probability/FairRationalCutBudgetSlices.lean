module

public import FairRationalCutPrefixSplit

@[expose] public section

namespace FairPrefixMasks

/-- Explicit shrinking rational remainder. This is pure arithmetic;
no mass for actual mask events is assumed. -/
def fairBudgetRemainder (ε : Rat) : Nat → Rat
  | 0 => ε
  | n+1 => fairBudgetRemainder ε n * (1/2)

def fairBudgetSlice (ε : Rat) (n : Nat) : Rat :=
  fairBudgetRemainder ε (n+2)

theorem fairBudgetRemainder_pos {ε : Rat} (hε : 0 < ε) (n : Nat) :
    0 < fairBudgetRemainder ε n := by
  induction n with
  | zero => exact hε
  | succ n ih =>
    have two : (0 : Rat) < 2 := by decide
    have one : (0 : Rat) < 1 := by decide
    have half : (0 : Rat) < 1/2 :=
      (Rat.lt_div_iff two).2 (by simpa only [Rat.zero_mul] using one)
    exact Rat.mul_pos ih half

theorem fairBudgetSlice_pos {ε : Rat} (hε : 0 < ε) (n : Nat) :
    0 < fairBudgetSlice ε n := fairBudgetRemainder_pos hε (n+2)

theorem fairBudgetRemainder_step (ε : Rat) (n : Nat) :
    fairBudgetRemainder ε (n+1) + fairBudgetRemainder ε (n+1) =
      fairBudgetRemainder ε n := by
  change fairBudgetRemainder ε n * (1/2) + fairBudgetRemainder ε n * (1/2) =
    fairBudgetRemainder ε n
  have one : (1/2 : Rat)+(1/2 : Rat) = 1 := by
    change (1 : Rat) * (2 : Rat)⁻¹ + (1 : Rat) * (2 : Rat)⁻¹ = 1
    have two : (2 : Rat) = 1+1 := Rat.natCast_add 1 1
    rw [← Rat.add_mul, ← two]
    exact Rat.mul_inv_cancel 2 (Rat.ne_of_gt (by decide : (0 : Rat) < 2))
  rw [← Rat.mul_add, one, Rat.mul_one]

/-- Exact combined overpayment of choosing one rational bracket and
one genuine approximately optimal cover for each row. -/
theorem fairBudgetSlice_prefix (ε : Rat) (N : Nat) :
    ratPrefixCost (fun i => fairBudgetSlice ε i + fairBudgetSlice ε i) N +
      fairBudgetRemainder ε N = ε := by
  induction N with
  | zero =>
    change (0 : Rat)+ε = ε
    exact Rat.zero_add ε
  | succ N ih =>
    rw [ratPrefixCost_succ]
    change ratPrefixCost (fun i => fairBudgetSlice ε i + fairBudgetSlice ε i) N +
      (fairBudgetRemainder ε (N+2) + fairBudgetRemainder ε (N+2)) +
        fairBudgetRemainder ε (N+1) = ε
    rw [fairBudgetRemainder_step ε (N+1), Rat.add_assoc, fairBudgetRemainder_step ε N]
    exact ih

theorem fairBudgetSlice_prefix_le {ε : Rat} (hε : 0 < ε) (N : Nat) :
    ratPrefixCost (fun i => fairBudgetSlice ε i + fairBudgetSlice ε i) N ≤ ε := by
  let paid := ratPrefixCost (fun i => fairBudgetSlice ε i + fairBudgetSlice ε i) N
  have h : (0 : Rat) ≤ fairBudgetRemainder ε N :=
    Rat.le_of_lt (fairBudgetRemainder_pos hε N)
  have up : paid ≤ paid + fairBudgetRemainder ε N := by
    simpa only [Rat.add_zero] using (Rat.add_le_add_left (c := paid)).mpr h
  exact Rat.le_trans up (by
    rw [fairBudgetSlice_prefix ε N]
    exact Rat.le_refl)

end FairPrefixMasks
