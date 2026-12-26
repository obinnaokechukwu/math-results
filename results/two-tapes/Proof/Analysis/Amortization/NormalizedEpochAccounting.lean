module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import TwoTapes.Schedule
public import NormalizedArityFourth
public import WeightedFailureSum

@[expose] public section

namespace TwoTapes

open scoped BigOperators

/-- Normalize a conditional epoch cost majorant without rounding the energies. -/
theorem normalizedEpochAccounting {ι : Type*}
    (S N H k τ : ℕ) (Λ₀ : ℝ)
    (nodes : Finset ι) (exponent length : ι → ℕ)
    (failed : ι → Bool) (energy : ι → ℝ)
    (hS : 2 ^ 25 ≤ S)
    (hHeight : (Nat.log 2 S + 1) * H ≤ 12 * S)
    (hCoeff : 0 ≤ Λ₀)
    (hExponent : ∀ i ∈ nodes, exponent i ≤ S)
    (hEnergyNonneg : ∀ i ∈ nodes, 0 ≤ energy i)
    (hEnergyTotal : (∑ i ∈ nodes, energy i) ≤ (k : ℝ) * (N : ℝ))
    (hFailed : ∀ i ∈ nodes, failed i = true →
      ((Schedule.arity (exponent i) * length i : ℕ) : ℝ) ≤
        ((Schedule.arity (exponent i) ^ 4 : ℕ) : ℝ) * energy i)
    (hEpoch : (τ : ℝ) ≤ Λ₀ *
      ((N : ℝ) * ((H : ℝ) + 2) +
        (∑ i ∈ nodes, if failed i then
          ((Schedule.arity (exponent i) * length i : ℕ) : ℝ) else 0))) :
    ((Nat.log 2 S + 1 : ℕ) : ℝ) * (τ : ℝ) ≤
      Λ₀ * (14 + 256 * (k : ℝ)) * (N : ℝ) * (S : ℝ) := by
  let r := Nat.log 2 S + 1
  let debit (i : ι) : ℝ := ((Schedule.arity (exponent i) * length i : ℕ) : ℝ)
  let fourth (i : ι) : ℝ := ((Schedule.arity (exponent i) ^ 4 : ℕ) : ℝ)
  let cap : ℝ := 256 * (S : ℝ)
  let F : ℝ := ∑ i ∈ nodes, if failed i then debit i else 0
  have rNonneg : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have capNonneg : 0 ≤ cap := mul_nonneg (Nat.cast_nonneg 256) (Nat.cast_nonneg S)
  have nNonneg : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have sPos : 0 < S := Nat.lt_of_lt_of_le (Nat.pow_pos (Nat.succ_pos 1)) hS
  have rLe : r ≤ S := Nat.succ_le_of_lt (Nat.log_lt_self 2 (Nat.ne_of_gt sPos))
  have ordinaryNat : r * (H + 2) ≤ 14 * S := by
    calc
      _ = r * H + 2 * r := by rw [Nat.mul_add, Nat.mul_comm r 2]
      _ ≤ 12 * S + 2 * S := Nat.add_le_add hHeight (Nat.mul_le_mul_left 2 rLe)
      _ = 14 * S := (Nat.add_mul 12 2 S).symm
  have ordinaryFactor : (r : ℝ) * ((H : ℝ) + 2) ≤ 14 * (S : ℝ) := by
    have h : ((r * (H + 2) : ℕ) : ℝ) ≤ ((14 * S : ℕ) : ℝ) :=
      Nat.cast_le.mpr ordinaryNat
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using h
  have ordinary : (r : ℝ) * ((N : ℝ) * ((H : ℝ) + 2)) ≤ 14 * ((N : ℝ) * (S : ℝ)) := by
    calc
      _ = (N : ℝ) * ((r : ℝ) * ((H : ℝ) + 2)) := mul_left_comm _ _ _
      _ ≤ (N : ℝ) * (14 * (S : ℝ)) := mul_le_mul_of_nonneg_left ordinaryFactor nNonneg
      _ = _ := mul_left_comm _ _ _
  have pointwise : ∀ i ∈ nodes, failed i = true → (r : ℝ) * debit i ≤ cap * energy i := by
    intro i hi hf
    have hNat : r * Schedule.arity (exponent i) ^ 4 ≤ 256 * S :=
      Schedule.normalizedArityFourth S (exponent i) hS (hExponent i hi)
    have hCast : ((r * Schedule.arity (exponent i) ^ 4 : ℕ) : ℝ) ≤ ((256 * S : ℕ) : ℝ) :=
      Nat.cast_le.mpr hNat
    rw [Nat.cast_mul, Nat.cast_mul] at hCast
    have arityCap : (r : ℝ) * fourth i ≤ cap := hCast
    calc
      _ ≤ (r : ℝ) * (fourth i * energy i) := mul_le_mul_of_nonneg_left (hFailed i hi hf) rNonneg
      _ = ((r : ℝ) * fourth i) * energy i := (mul_assoc _ _ _).symm
      _ ≤ cap * energy i := mul_le_mul_of_nonneg_right arityCap (hEnergyNonneg i hi)
  have scale : ∀ z : Finset ι,
      (r : ℝ) * (∑ i ∈ z, if failed i then debit i else 0) =
        ∑ i ∈ z, if failed i then (r : ℝ) * debit i else 0 := by
    intro z
    induction z using Finset.cons_induction with
    | empty => simp only [Finset.sum_empty, mul_zero]
    | cons i z hi ih =>
      have sumAdd (f : ι → ℝ) :
          (∑ j ∈ z.cons i hi, f j) = f i + ∑ j ∈ z, f j := by
        change (Multiset.map f (Multiset.cons i z.val)).sum =
          f i + (Multiset.map f z.val).sum
        rw [Multiset.map_cons, Multiset.sum_cons]
      have scaleOne : (r : ℝ) * (if failed i then debit i else 0) =
          if failed i then (r : ℝ) * debit i else 0 := by
        by_cases hf : failed i = true
        · exact (congrArg (fun z : ℝ => (r : ℝ) * z) (ite_eq_left hf)).trans (ite_eq_left hf).symm
        · exact ((congrArg (fun z : ℝ => (r : ℝ) * z) (ite_eq_right hf)).trans
            (mul_zero _)).trans (ite_eq_right hf).symm
      rw [sumAdd (fun j => if failed j then debit j else 0),
        sumAdd (fun j => if failed j then (r : ℝ) * debit j else 0), mul_add, scaleOne, ih]
  have failure : (r : ℝ) * F ≤ (256 * (k : ℝ)) * ((N : ℝ) * (S : ℝ)) := by
    calc
      (r : ℝ) * F = (∑ i ∈ nodes, if failed i then (r : ℝ) * debit i else 0) := scale nodes
      _ ≤ cap * ∑ i ∈ nodes, energy i :=
        TwoTapes.weighted_failure_sum nodes failed energy (fun i => (r : ℝ) * debit i)
          cap hEnergyNonneg capNonneg pointwise
      _ ≤ cap * ((k : ℝ) * (N : ℝ)) := mul_le_mul_of_nonneg_left hEnergyTotal capNonneg
      _ = (256 * (k : ℝ)) * ((S : ℝ) * (N : ℝ)) := mul_mul_mul_comm 256 (S : ℝ) (k : ℝ) (N : ℝ)
      _ = _ := congrArg (fun z : ℝ => (256 * (k : ℝ)) * z) (mul_comm _ _)
  change (r : ℝ) * (τ : ℝ) ≤ _
  let O : ℝ := (N : ℝ) * ((H : ℝ) + 2)
  let P : ℝ := (N : ℝ) * (S : ℝ)
  let K : ℝ := 256 * (k : ℝ)
  calc
    _ ≤ (r : ℝ) * (Λ₀ * (O + F)) := mul_le_mul_of_nonneg_left hEpoch rNonneg
    _ = Λ₀ * ((r : ℝ) * (O + F)) := mul_left_comm _ _ _
    _ = Λ₀ * ((r : ℝ) * O + (r : ℝ) * F) := congrArg (fun z : ℝ => Λ₀ * z) (mul_add _ _ _)
    _ ≤ Λ₀ * (14 * P + K * P) := mul_le_mul_of_nonneg_left (add_le_add ordinary failure) hCoeff
    _ = Λ₀ * ((14 + K) * P) := congrArg (fun z : ℝ => Λ₀ * z) (add_mul 14 K P).symm
    _ = (Λ₀ * (14 + K)) * P := (mul_assoc Λ₀ (14 + K) P).symm
    _ = _ := (mul_assoc (Λ₀ * (14 + K)) (N : ℝ) (S : ℝ)).symm

end TwoTapes
