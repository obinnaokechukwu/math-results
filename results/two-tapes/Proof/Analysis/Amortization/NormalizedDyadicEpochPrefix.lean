module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import TwoTapes.Schedule
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import NormalizedEpochRateTransfer
public import WeightedFailureSum

@[expose] public section

namespace TwoTapes.Schedule

/-- For dyadic epochs of length `2^j`, sum the normalized whole-epoch
bounds from `J` onward, retaining the actual cost of the earlier epochs. -/
theorem normalizedDyadicEpochPrefix
    (S T J k : ℕ) (cost : ℕ → ℕ) (Λ₀ : ℝ)
    (hΛ : 0 ≤ Λ₀) (hT : 2 ^ S ≤ T)
    (hEpoch : ∀ j : ℕ, J ≤ j → j ≤ S →
      ((Nat.log 2 j + 1 : ℕ) : ℝ) * (cost j : ℝ) ≤
        Λ₀ * (14 + 256 * (k : ℝ)) * ((2 ^ j : ℕ) : ℝ) * (j : ℝ)) :
    (Nat.log 2 S : ℝ) * (Finset.range (S + 1)).sum (fun j => (cost j : ℝ)) ≤
      (Nat.log 2 S : ℝ) *
          (Finset.range (S + 1)).sum (fun j => if j < J then (cost j : ℝ) else 0) +
        2 * (Λ₀ * (14 + 256 * (k : ℝ))) * (T : ℝ) * (S : ℝ) := by
  let t : ℝ := (Nat.log 2 S : ℝ)
  let A : ℝ := Λ₀ * (14 + 256 * (k : ℝ))
  let w (j : ℕ) : ℝ := ((2 ^ j : ℕ) : ℝ)
  let c (j : ℕ) : ℝ := (cost j : ℝ)
  let early (j : ℕ) : ℝ := if j < J then c j else 0
  let late (j : ℕ) : Bool := decide (J ≤ j)
  let z := Finset.range (S + 1)
  have hA : 0 ≤ A :=
    mul_nonneg hΛ (add_nonneg (Nat.cast_nonneg 14)
      (mul_nonneg (Nat.cast_nonneg 256) (Nat.cast_nonneg k)))
  have hcap : 0 ≤ A * (S : ℝ) := mul_nonneg hA (Nat.cast_nonneg S)
  have hw (j : ℕ) : 0 ≤ w j := Nat.cast_nonneg _
  -- Transfer each late epoch to the common prefix rate.
  have localLate : ∀ j ∈ z, late j = true → t * c j ≤ (A * (S : ℝ)) * w j := by
    intro j hj hf
    have js : j ≤ S := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have jJ : J ≤ j := of_decide_eq_true hf
    exact normalizedEpochRateTransfer S j (cost j) A (w j) js hA (hw j) (hEpoch j jJ js)
  have tailBound :
      z.sum (fun j => if late j then t * c j else 0) ≤ (A * (S : ℝ)) * z.sum w :=
    TwoTapes.weighted_failure_sum z late w (fun j => t * c j) (A * (S : ℝ))
      (fun j _ => hw j) hcap localLate
  -- Align the range sum with Schedule's already bounded dyadic total.
  have weights (n : ℕ) :
      (Finset.range n).sum w = (epochTotal n : ℝ) := by
    induction n with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, epochTotal, Nat.cast_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ w n, ih]
      exact (Nat.cast_add (epochTotal n) (2 ^ n)).symm
  have weightCast : (epochTotal (S + 1) : ℝ) < ((2 * T : ℕ) : ℝ) :=
    Nat.cast_lt.mpr (epoch_prefix_budget hT)
  have weightBound : z.sum w ≤ 2 * (T : ℝ) := by
    change (Finset.range (S + 1)).sum w ≤ _
    rw [weights]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using le_of_lt weightCast
  -- Keep the actual early summands, including when the late range is empty.
  have scale (f : ℕ → ℝ) (n : ℕ) :
      t * (Finset.range n).sum f = (Finset.range n).sum (fun j => t * f j) := by
    induction n with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ f n, Finset.sum_range_succ (fun j => t * f j) n,
        mul_add, ih]
  have item (j : ℕ) : t * c j = t * early j + (if late j then t * c j else 0) := by
    change t * c j = t * (if j < J then c j else 0) + (if late j then t * c j else 0)
    by_cases hj : j < J
    · have hn : late j ≠ true := fun hf => (Nat.not_le_of_gt hj) (of_decide_eq_true hf)
      rw [ite_eq_left hj, ite_eq_right hn, add_zero]
    · have hy : late j = true := decide_eq_true (Nat.le_of_not_gt hj)
      rw [ite_eq_right hj, ite_eq_left hy, mul_zero, zero_add]
  change t * z.sum c ≤ t * z.sum early + 2 * A * (T : ℝ) * (S : ℝ)
  calc
    t * z.sum c = z.sum (fun j => t * c j) := scale c _
    _ = z.sum (fun j => t * early j + (if late j then t * c j else 0)) :=
      Finset.sum_congr rfl (fun j _ => item j)
    _ = z.sum (fun j => t * early j) + z.sum (fun j => if late j then t * c j else 0) :=
      Finset.sum_add_distrib
    _ = t * z.sum early + z.sum (fun j => if late j then t * c j else 0) :=
      congrArg (fun x : ℝ => x + z.sum (fun j => if late j then t * c j else 0))
        (scale early (S + 1)).symm
    _ ≤ t * z.sum early + (A * (S : ℝ)) * z.sum w := add_le_add (le_refl (t * z.sum early)) tailBound
    _ ≤ t * z.sum early + (A * (S : ℝ)) * (2 * (T : ℝ)) :=
      add_le_add (le_refl (t * z.sum early)) (mul_le_mul_of_nonneg_left weightBound hcap)
    _ = _ := congrArg (fun x : ℝ => t * z.sum early + x) (calc
      (A * (S : ℝ)) * (2 * (T : ℝ)) = (A * 2) * ((S : ℝ) * (T : ℝ)) :=
        mul_mul_mul_comm A (S : ℝ) 2 (T : ℝ)
      _ = (2 * A) * ((S : ℝ) * (T : ℝ)) :=
        congrArg (fun x : ℝ => x * ((S : ℝ) * (T : ℝ))) (mul_comm A 2)
      _ = (2 * A) * ((T : ℝ) * (S : ℝ)) :=
        congrArg (fun x : ℝ => (2 * A) * x) (mul_comm (S : ℝ) (T : ℝ))
      _ = 2 * A * (T : ℝ) * (S : ℝ) := (mul_assoc (2 * A) (T : ℝ) (S : ℝ)).symm)

end TwoTapes.Schedule
