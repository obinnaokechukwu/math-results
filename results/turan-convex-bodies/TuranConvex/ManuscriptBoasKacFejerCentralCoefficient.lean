module
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Analysis.Complex.Norm

open Polynomial

namespace Turan

public theorem boas_fejer_central_coefficient (p Q : Polynomial ℂ) (n : ℕ)
    (hQ : Q = p * (p.reflect n).map (starRingEnd ℂ)) :
    ∑ j ∈ Finset.range (n+1), ‖p.coeff j‖ ^ 2 = (Q.coeff n).re := by
  have H : Q.coeff n = ∑ j ∈ Finset.range (n+1), ((‖p.coeff j‖ ^ 2 : ℝ) : ℂ) := by
    rw [hQ, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => p.coeff i * ((p.reflect n).map (starRingEnd ℂ)).coeff j) n]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hix : n - (n-j) = j := Nat.sub_sub_self hjn
    rw [Polynomial.coeff_map, Polynomial.coeff_reflect,
      Polynomial.revAt_le (Nat.sub_le n j), hix]
    change p.coeff j * starRingEnd ℂ (p.coeff j) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have HR := congrArg Complex.reAddGroupHom H
  rw [map_sum] at HR
  exact HR.symm

public theorem boas_fejer_actual_padded_coefficient_norm (p : Polynomial ℂ) (n m : ℕ)
    (hm : n+1 ≤ m) (hdeg : p.natDegree ≤ n) :
    ∑ j ∈ Finset.range m, ‖p.coeff j‖ ^ 2 =
      ∑ j ∈ Finset.range (n+1), ‖p.coeff j‖ ^ 2 := by
  symm
  apply Finset.sum_subset
  · intro j hj
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hm)
  · intro j _ hj
    have H : n < j := Nat.succ_le_iff.mp (Nat.le_of_not_lt (fun h => hj (Finset.mem_range.mpr h)))
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg H), norm_zero, zero_pow (by decide)]

end Turan
