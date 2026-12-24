module
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_minimum_real_quadratic_linear_zero
    (A B : ℝ) (hA : 0 ≤ A) (h : ∀ t : ℝ, 0 ≤ t^2*A - 2*t*B) :
    B = 0 := by
  by_contra hb
  have h₁ : 0 < A + 1 := add_pos_of_nonneg_of_pos hA zero_lt_one
  have h₂ : 0 < A + 2 := add_pos_of_nonneg_of_pos hA zero_lt_two
  have hh := mul_nonneg (h (B/(A+1))) (sq_nonneg (A+1))
  have he : ((B/(A+1))^2*A - 2*(B/(A+1))*B)*(A+1)^2 =
      -(B^2*(A+2)) := by
    field_simp [h₁.ne']
    ring
  rw [he] at hh
  exact (not_le_of_gt (mul_pos (sq_pos_of_ne_zero hb) h₂)) (neg_nonneg.mp hh)

public theorem manuscript_complex_scalar_norm_square_sub_real_smul
    (z w : ℂ) (t : ℝ) :
    ‖z - (t : ℂ) * w‖^2 =
      ‖z‖^2 + t^2 * ‖w‖^2 - (2*t) * (z * conj w).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

end TuranConvex
