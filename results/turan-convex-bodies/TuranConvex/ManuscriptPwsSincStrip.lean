module
public import TuranConvex.ManuscriptComplexSincCore
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

open Metric Set

namespace TuranConvex

public theorem manuscript_complex_sin_norm_le_exp_abs_im (z : ℂ) :
    ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have hm : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp_mul_I, Complex.neg_im, neg_neg]
    exact Real.exp_le_exp.mpr (le_abs_self _)
  have hp : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp_mul_I]
    exact Real.exp_le_exp.mpr (neg_le_abs _)
  have H : 2 * ‖Complex.sin z‖ ≤ Real.exp |z.im| + Real.exp |z.im| := by
    calc
      _ = ‖(2 : ℂ) * Complex.sin z‖ := by
        rw [norm_mul]
        norm_num
      _ = ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ := by
        rw [Complex.two_sin, norm_mul, Complex.norm_I, mul_one]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hm hp)
  linarith

public theorem manuscript_complex_sinc_strip_decay :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ,
      ‖manuscript_complex_sinc z‖ ≤ M * Real.exp |z.im| / (1 + |z.re|) := by
  have hc : Continuous manuscript_complex_sinc :=
    continuous_iff_continuousAt.mpr fun z => (manuscript_complex_sinc_analytic z).continuousAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc.continuousOn
  let B := max C 1
  have hB : 1 ≤ B := le_max_right _ _
  refine ⟨2 * B, by linarith, fun z => ?_⟩
  have hE : 1 ≤ Real.exp |z.im| := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (abs_nonneg _)
  apply (le_div_iff₀ (by positivity : 0 < 1 + |z.re|)).2
  by_cases hz : ‖z‖ ≤ 1
  · have hS : ‖manuscript_complex_sinc z‖ ≤ B :=
      (hC z (by simpa only [mem_closedBall, dist_zero_right] using hz)).trans (le_max_left _ _)
    have hr : 1 + |z.re| ≤ 2 := by linarith [Complex.abs_re_le_norm z]
    calc
      _ ≤ B * 2 := mul_le_mul hS hr (by positivity) (by linarith)
      _ = 2 * B := mul_comm _ _
      _ ≤ _ := le_mul_of_one_le_right (by linarith) hE
  · have hzn : z ≠ 0 := by
      intro h
      exact hz (by simp [h])
    have hN : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hzn
    have hr : 1 + |z.re| ≤ 2 * ‖z‖ := by
      linarith [Complex.abs_re_le_norm z, lt_of_not_ge hz]
    calc
      _ ≤ ‖manuscript_complex_sinc z‖ * (2 * ‖z‖) :=
        mul_le_mul_of_nonneg_left hr (norm_nonneg _)
      _ = 2 * ‖Complex.sin z‖ := by
        rw [manuscript_complex_sinc_nonzero hzn, norm_div]
        calc
          _ = 2 * ((‖Complex.sin z‖ / ‖z‖) * ‖z‖) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hN]
      _ ≤ 2 * Real.exp |z.im| :=
        mul_le_mul_of_nonneg_left (manuscript_complex_sin_norm_le_exp_abs_im z) (by norm_num)
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right (by linarith : 2 ≤ 2 * B) (Real.exp_nonneg _)

end TuranConvex
