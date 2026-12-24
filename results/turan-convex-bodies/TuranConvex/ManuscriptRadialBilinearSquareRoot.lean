module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import TuranConvex.ManuscriptSharpRadialRoot

open scoped BigOperators

namespace TuranConvex

/-- The bilinear square sum, not the Hermitian norm. The argument is the
manuscript's physical frequency ξ, whose forward phase is exp(−i x·ξ).
If t denotes a cycles-frequency variable, substitute ξ = 2π t
in both real and imaginary parts. No 2π is absorbed into this form. -/
public theorem manuscript_radial_bilinear_square_expansions
    {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    let Q : ℂ := ∑ j : Fin d, ((x j : ℂ) + Complex.I * (y j : ℂ))^2
    Q.re = ‖x‖^2 - ‖y‖^2 ∧ Q.im = 2 * inner ℝ x y := by
  let Q : ℂ := ∑ j : Fin d, ((x j : ℂ) + Complex.I * (y j : ℂ))^2
  have hre (j : Fin d) :
      (((x j : ℂ) + Complex.I * (y j : ℂ))^2).re = (x j)^2 - (y j)^2 := by
    simp [pow_two, Complex.mul_re, Complex.mul_im]
  have him (j : Fin d) :
      (((x j : ℂ) + Complex.I * (y j : ℂ))^2).im = 2 * (x j * y j) := by
    simp [pow_two, Complex.mul_re, Complex.mul_im, two_mul, mul_comm]
  have hinn : inner ℝ x y = ∑ j : Fin d, x j * y j := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_comm]
  change Q.re = _ ∧ Q.im = _
  constructor
  · unfold Q
    rw [Complex.re_sum, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => hre j)
  · unfold Q
    rw [Complex.im_sum, hinn, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => him j)

/-- The exact sharp, branch-independent tube bound needed by both radial
lifts. This statement does not construct a lift or assert inverse support. -/
public theorem manuscript_radial_bilinear_square_root_imaginary_bound
    {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (w : ℂ)
    (hw : w^2 = ∑ j : Fin d, ((x j : ℂ) + Complex.I * (y j : ℂ))^2) :
    |w.im| ≤ ‖y‖ :=
  let Q : ℂ := ∑ j : Fin d, ((x j : ℂ) + Complex.I * (y j : ℂ))^2
  let h := manuscript_radial_bilinear_square_expansions x y
  manuscript_radial_root_imaginary_bound ‖x‖ ‖y‖ (inner ℝ x y)
    (norm_nonneg x) (norm_nonneg y) (abs_real_inner_le_norm x y) w Q hw h.1 h.2

end TuranConvex
