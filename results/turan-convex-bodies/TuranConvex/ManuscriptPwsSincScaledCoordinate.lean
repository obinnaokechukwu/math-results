module
public import TuranConvex.ManuscriptPwsSincStrip
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

namespace TuranConvex

public theorem manuscript_sinc_scaled_strip_coordinate
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hS : ∀ z : ℂ,
      ‖manuscript_complex_sinc z‖ ≤ M * Real.exp |z.im| / (1 + |z.re|))
    (x y : ℝ) :
    ‖manuscript_complex_sinc ((ε : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      (M / ε) * Real.exp (ε * |y|) / (1 + |x|) := by
  let z : ℂ := (ε : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)
  have hre : z.re = ε * x := by
    simp only [z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re]
    rw [Complex.I_re, mul_zero, add_zero]
  have him : z.im = ε * y := by
    simp only [z, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      zero_add, Complex.add_im]
    rw [Complex.I_im, mul_one]
  have hpos : 0 < ε * (1 + |x|) := mul_pos hε (by positivity)
  have hden : ε * (1 + |x|) ≤ 1 + ε * |x| := by linarith
  calc
    _ ≤ M * Real.exp (ε * |y|) / (1 + ε * |x|) := by
      simpa only [hre, him, abs_mul, abs_of_pos hε] using hS z
    _ ≤ M * Real.exp (ε * |y|) / (ε * (1 + |x|)) :=
      div_le_div_of_nonneg_left (by positivity) hpos hden
    _ = _ := by rw [div_mul_eq_div_div, div_mul_eq_mul_div]

end TuranConvex
