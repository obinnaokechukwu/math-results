module
public import TuranConvex.ActualRotationPolynomialEval
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace TuranConvex

@[expose] public noncomputable def actual_casimir_polynomial
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C (-(1:ℝ)/2)*
    (∑ i:Fin d,∑ j∈Finset.univ.erase i,
      actual_rotation_polynomial d i j (actual_rotation_polynomial d i j P))

/-- The actual Casimir polynomial evaluates as the genuine sum of
second coordinate-rotation derivatives, with each unordered plane
counted twice. The spectral monomial and integration routes can now
independently use exactly this common physical polynomial. -/
public theorem actual_casimir_polynomial_wedge_sum
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval x.ofLp (actual_casimir_polynomial d P)=
      -(∑ i:Fin d,∑ j∈Finset.univ.erase i,
        actual_polynomial_wedge d i j (actual_rotation_polynomial d i j P) x)/2 := by
  classical
  rw [actual_casimir_polynomial,map_mul,MvPolynomial.eval_C,map_sum]
  simp_rw [map_sum]
  have hEq : (∑ i:Fin d,∑ j∈Finset.univ.erase i,
      MvPolynomial.eval x.ofLp (actual_rotation_polynomial d i j (actual_rotation_polynomial d i j P)))=
      ∑ i:Fin d,∑ j∈Finset.univ.erase i,
        actual_polynomial_wedge d i j (actual_rotation_polynomial d i j P) x := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j hj
    exact actual_rotation_polynomial_eval d i j (Finset.ne_of_mem_erase hj).symm _ x
  rw [hEq]
  ring

end TuranConvex
