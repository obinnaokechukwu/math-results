module
public import TuranConvex.ManuscriptPwsBasisInverseNorm
public import TuranConvex.ManuscriptPwsSincAxisShift
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.Constructions

open scoped BigOperators

namespace TuranConvex

public theorem manuscript_pws_axis_lift_norm_bounds
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (e : Fin d) (x : Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let z := manuscript_pws_complex_chart_inverse b (manuscript_pws_axis_shift e x t)
    ‖(WithLp.toLp 2 (fun j => (z j).im) : EuclideanSpace ℝ (Fin d))‖ = t ∧
      ‖z‖ ≤ t + ∑ j, |x j| := by
  let Z := manuscript_pws_axis_shift e x t
  let z := manuscript_pws_complex_chart_inverse b Z
  have hZre (j : Fin d) : (Z j).re = x j := by
    simp only [Z, manuscript_pws_axis_shift, Complex.add_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero, Complex.ofReal_re]
  have hZim (j : Fin d) : (Z j).im = if j = e then t else 0 := by
    simp only [Z, manuscript_pws_axis_shift, Complex.add_im, Complex.mul_I_im,
      Complex.ofReal_im, zero_add, Complex.ofReal_re]
  have hY : (WithLp.toLp 2 (fun j => (Z j).im) : EuclideanSpace ℝ (Fin d)) =
      PiLp.single 2 e t := by
    ext j
    rw [PiLp.toLp_apply, hZim, PiLp.single_apply]
  have hIm : ‖(WithLp.toLp 2 (fun j => (z j).im) : EuclideanSpace ℝ (Fin d))‖ = t :=
    (manuscript_pws_complex_chart_inverse_preserves_real_and_imag_norms b Z).2.trans
      (by rw [hY, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg ht])
  have he (i j : Fin d) : ‖b i j‖ ≤ 1 :=
    (PiLp.norm_apply_le (b i) j).trans_eq (b.orthonormal.norm_eq_one i)
  let Y := fun j => if j = e then t else (0 : ℝ)
  have hYsum : (∑ j, Y j) = t := by
    classical
    simp [Y]
  refine ⟨hIm, (pi_norm_le_iff_of_nonneg (add_nonneg ht
    (Finset.sum_nonneg fun j _ => abs_nonneg (x j)))).2 ?_⟩
  intro j
  calc
    ‖z j‖ ≤ ∑ i, ‖Z i * ((b i j : ℝ) : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i, (|x i| + Y i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Complex.norm_real]
      calc
        ‖Z i‖ * ‖b i j‖ ≤ ‖Z i‖ * 1 := mul_le_mul_of_nonneg_left (he i j) (norm_nonneg _)
        _ = ‖Z i‖ := mul_one _
        _ ≤ _ := by
          have hy : 0 ≤ Y i := by by_cases h : i = e <;> simp [Y, h, ht]
          have hZi : (Z i).im = Y i := hZim i
          simpa only [hZre, hZi, abs_of_nonneg hy] using
            Complex.norm_le_abs_re_add_abs_im (Z i)
    _ = _ := by rw [Finset.sum_add_distrib, hYsum, add_comm]

end TuranConvex
