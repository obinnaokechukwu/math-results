module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.BigOperators

open scoped BigOperators

namespace TuranConvex

public theorem manuscript_pws_onb_real_phase_dot
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (ξ x : EuclideanSpace ℝ (Fin d)) :
    (∑ j, b.repr ξ j * b.repr x j) = inner ℝ ξ x := by
  calc
    _ = ∑ j, inner ℝ ξ (b j) * inner ℝ (b j) x := by
      apply Finset.sum_congr rfl
      intro j _
      rw [b.repr_apply_apply, b.repr_apply_apply, real_inner_comm (b j) ξ]
    _ = _ := b.sum_inner_mul_inner ξ x

@[expose] public noncomputable def manuscript_pws_complex_chart_inverse
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (z : Fin d → ℂ) (j : Fin d) : ℂ :=
  ∑ i, z i * ((b i j : ℝ) : ℂ)

public theorem manuscript_pws_complex_chart_inverse_re
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (z : Fin d → ℂ) (j : Fin d) :
    (manuscript_pws_complex_chart_inverse b z j).re = ∑ i, (z i).re * b i j := by
  simp only [manuscript_pws_complex_chart_inverse, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

public theorem manuscript_pws_complex_chart_inverse_im
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (z : Fin d → ℂ) (j : Fin d) :
    (manuscript_pws_complex_chart_inverse b z j).im = ∑ i, (z i).im * b i j := by
  simp only [manuscript_pws_complex_chart_inverse, Complex.im_sum, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

end TuranConvex
