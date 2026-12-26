module

public import Mathlib.Data.Nat.Log
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace TwoTapes.Schedule

def decrement (s : ℕ) : ℕ := min s (2 + Nat.log 2 s / 5)

def arity (s : ℕ) : ℕ := 2 ^ decrement s

/-- A concrete finite chain with a certified minimum decrease per edge. -/
inductive Descent (d : ℕ) : ℕ → ℕ → ℕ → Prop
  | nil (s : ℕ) : Descent d s s 0
  | cons {s mid last n : ℕ} (h : mid + d ≤ s)
      (tail : Descent d mid last n) : Descent d s last (n + 1)

theorem Descent.budget {d s last n : ℕ} (h : Descent d s last n) :
    last + d * n ≤ s := by
  induction h with
  | nil s => simp
  | cons h tail ih =>
      rw [Nat.mul_succ]
      omega

/-- At upper levels the two branches of min both give the same
certified lower decrement. The logarithm inequality is explicit. -/
theorem decrement_at_least {s d : ℕ}
    (hs : d ≤ s) (hlog : d ≤ 2 + Nat.log 2 s / 5) :
    d ≤ decrement s := by
  unfold decrement
  exact le_min hs hlog

/-- Apply only after proving the guarded upper prefix and the strict
unit descent of the remaining chain, with the same cut altitude. -/
theorem split_budget {d S cut final high low cutoff : ℕ}
    (upper : Descent d S cut high) (lower : Descent 1 cut final low)
    (hcut : cut ≤ cutoff) : d * high ≤ S ∧ low ≤ cutoff := by
  have hu := upper.budget
  have hl := lower.budget
  simp only [Nat.one_mul] at hl
  omega

/-- Epoch sizes 1,...,2^(n-1), zero for n=0. -/
def epochTotal : ℕ → ℕ
  | 0 => 0
  | n+1 => epochTotal n + 2^n

theorem epochTotal_eq (n : ℕ) : epochTotal n + 1 = 2^n := by
  induction n with
  | zero => simp [epochTotal]
  | succ n ih =>
      rw [epochTotal, Nat.pow_succ]
      omega

/-- If T is in the epoch of size 2^s, one-based, the sum of all
whole epoch capacities through that epoch is strictly below 2*T. -/
theorem epoch_prefix_budget {s T : ℕ} (hT : 2^s ≤ T) :
    epochTotal (s+1) < 2*T := by
  have h := epochTotal_eq (s+1)
  rw [Nat.pow_succ] at h
  omega

end TwoTapes.Schedule
