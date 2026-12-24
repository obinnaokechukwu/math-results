module
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Nat.Choose.Bounds

open scoped BigOperators

namespace TuranConvex

public theorem manuscript_finite_reciprocal_jet_majorant
    (P Q : ℕ → ℂ) (hP : ∀ n, ‖P n‖ ≤ 1) (hQ₀ : Q 0 = 1)
    (hQ : ∀ n : ℕ, Q (n+1) =
      -(∑ i ∈ Finset.range (n+1), ((n+1).choose i : ℂ) * Q i * P (n+1-i)))
    (N : ℕ) :
    let C := (↑(N+1) : ℝ) * 2^N + 1
    ∀ n ≤ N, ‖Q n‖ ≤ C^n := by
  intro C n
  have h2 : (1 : ℝ) ≤ 2 := one_le_two
  have hC : 1 ≤ C := by
    change 1 ≤ (↑(N+1) : ℝ) * 2^N + 1
    exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _))
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    cases n with
    | zero => rw [hQ₀, ← (Complex.ofReal_one : ((1 : ℝ) : ℂ) = 1), Complex.norm_real, Real.norm_of_nonneg zero_le_one, pow_zero]
    | succ n =>
      have hTerm (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
          ‖((n+1).choose i : ℂ) * Q i * P (n+1-i)‖ ≤ (2 : ℝ)^N * C^n := by
        have hi' : i < n+1 := Finset.mem_range.mp hi
        have hQi : ‖Q i‖ ≤ C^n := (ih i hi' (hi'.le.trans hn)).trans
          (pow_le_pow_right₀ hC (Nat.le_of_lt_succ hi'))
        have hChoose₀ : (↑((n+1).choose i) : ℝ) ≤ (2 : ℝ)^(n+1) := by
          exact_mod_cast Nat.choose_le_two_pow (n+1) i
        have hChoose := hChoose₀.trans (pow_le_pow_right₀ h2 hn)
        rw [Complex.norm_mul,Complex.norm_mul,Complex.norm_natCast]
        calc
          _ ≤ ((↑((n+1).choose i) : ℝ) * C^n) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hQi (Nat.cast_nonneg _)) (hP _)
              (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hC0 _))
          _ ≤ _ := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_right hChoose (pow_nonneg hC0 _)
      rw [hQ n,Complex.norm_neg']
      calc
        _ ≤ ∑ i ∈ Finset.range (n+1), ‖((n+1).choose i : ℂ) * Q i * P (n+1-i)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range (n+1), (2 : ℝ)^N * C^n := Finset.sum_le_sum hTerm
        _ = (↑(n+1) : ℝ) * ((2 : ℝ)^N * C^n) := by
          rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        _ ≤ C ^ (n+1) := by
          rw [← mul_assoc,pow_succ,mul_comm (C^n) C]
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hC0 _)
          exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (pow_nonneg zero_le_two N)).trans
            (by change (↑N : ℝ) * 2^N ≤ (↑(N+1) : ℝ) * 2^N + 1
                exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ N))
                  (pow_nonneg zero_le_two N)).trans (le_add_of_nonneg_right zero_le_one))

end TuranConvex
