module
public import TuranConvex.ManuscriptPwsSincAxisShift
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Complex.BigOperators

open scoped BigOperators

namespace TuranConvex

public theorem manuscript_pws_positive_phase_axis_norm
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι) (x w : ι → ℝ) (t : ℝ) :
    ‖Complex.exp ((∑ j, (manuscript_pws_axis_shift e x t j) * (w j : ℂ)) * Complex.I)‖ =
      Real.exp (-(t * w e)) := by
  rw [Complex.norm_exp_mul_I]
  congr 2
  calc
    _ = ∑ j : ι, (if j = e then t * w j else 0) := by
      rw [Complex.im_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [manuscript_pws_axis_shift, Complex.mul_im, Complex.ofReal_im, mul_zero,
        Complex.ofReal_re, zero_add, Complex.add_im, zero_mul, add_zero]
      by_cases hj : j = e
      · simp only [ite_eq_left hj, Complex.I_im, mul_one]
      · simp only [ite_eq_right hj, zero_mul]
    _ = _ := Fintype.sum_ite_eq' e (fun j => t * w j)

end TuranConvex
