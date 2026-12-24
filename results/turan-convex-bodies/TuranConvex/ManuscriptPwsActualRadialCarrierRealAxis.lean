module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.BigOperators

open scoped BigOperators

namespace TuranConvex

public theorem manuscript_radial_square_on_real_carrier
    {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (∑ j : Fin d, (x j : ℂ)^2) = (‖x‖ : ℂ)^2 := by
  rw [← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ => (Complex.ofReal_pow _ _).symm

public theorem manuscript_even_factor_on_real_carrier
    {d : ℕ} (f A : ℂ → ℂ) (hA : ∀ r, f r = A (r^2))
    (x : EuclideanSpace ℝ (Fin d)) :
    A (∑ j : Fin d, (x j : ℂ)^2) = f (‖x‖ : ℂ) := by
  rw [manuscript_radial_square_on_real_carrier, hA (‖x‖ : ℂ)]

public theorem manuscript_odd_coordinate_factor_norm_on_real_carrier
    {d : ℕ} (f D : ℂ → ℂ) (hD : ∀ r, f r = r * D (r^2))
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖(x k : ℂ) * D (∑ j : Fin d, (x j : ℂ)^2)‖ ≤ ‖f (‖x‖ : ℂ)‖ := by
  rw [manuscript_radial_square_on_real_carrier, hD (‖x‖ : ℂ), norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x)]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x k) (norm_nonneg _)

end TuranConvex
