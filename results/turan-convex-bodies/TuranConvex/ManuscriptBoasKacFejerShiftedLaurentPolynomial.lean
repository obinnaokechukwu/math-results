module
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.Complex.Norm

open Polynomial
open scoped BigOperators

namespace TuranConvex

@[expose] public noncomputable def manuscript_fejer_shifted_laurent_polynomial
    (n : ℕ) (a : ℤ → ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
    monomial ((k + (n : ℤ)).toNat) (a k)

public theorem manuscript_fejer_shifted_laurent_polynomial_degree_le
    (n : ℕ) (a : ℤ → ℂ) :
    (manuscript_fejer_shifted_laurent_polynomial n a).natDegree ≤ 2*n := by
  unfold manuscript_fejer_shifted_laurent_polynomial
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have h := Finset.mem_Icc.mp hk
  exact (natDegree_monomial_le (a k)).trans (by omega)

public theorem manuscript_fejer_shifted_laurent_polynomial_circle_value
    (n : ℕ) (a : ℤ → ℂ) (z : ℂ) (hz : z ≠ 0) :
    (manuscript_fejer_shifted_laurent_polynomial n a).eval z * z^(-(n : ℤ)) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), a k * z^k := by
  let S := Finset.Icc (-(n : ℤ)) (n : ℤ)
  have heval : (manuscript_fejer_shifted_laurent_polynomial n a).eval z =
      ∑ k ∈ S, a k * z ^ ((k + (n : ℤ)).toNat) := by
    change (Polynomial.evalRingHom z) (∑ k ∈ S, monomial ((k + (n : ℤ)).toNat) (a k)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun k _ => eval_monomial)
  rw [heval, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hk₀ := (Finset.mem_Icc.mp hk).1
  have he : (((k + (n : ℤ)).toNat : ℕ) : ℤ) + -(n : ℤ) = k := by omega
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hz, he]

end TuranConvex
