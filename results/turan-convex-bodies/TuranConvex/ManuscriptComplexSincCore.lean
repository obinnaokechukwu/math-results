module
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

namespace TuranConvex

@[expose] public noncomputable def manuscript_complex_sinc : ℂ → ℂ :=
  dslope Complex.sin 0

public theorem manuscript_complex_sinc_analytic (z : ℂ) :
    AnalyticAt ℂ manuscript_complex_sinc z :=
  analyticAt_dslope.mpr Complex.analyticAt_sin

public theorem manuscript_complex_sinc_zero : manuscript_complex_sinc 0 = 1 := by
  rw [manuscript_complex_sinc, dslope_same, (Complex.hasDerivAt_sin 0).deriv, Complex.cos_zero]

public theorem manuscript_complex_sinc_nonzero {z : ℂ} (hz : z ≠ 0) :
    manuscript_complex_sinc z = Complex.sin z / z := by
  simp only [manuscript_complex_sinc, dslope_of_ne _ hz, slope_def_field, Complex.sin_zero,
    sub_zero]

public theorem manuscript_complex_sinc_ofReal (x : ℝ) :
    manuscript_complex_sinc (x : ℂ) = (Real.sinc x : ℂ) := by
  by_cases h : x = 0
  · subst x
    simp only [Complex.ofReal_zero, manuscript_complex_sinc_zero, Real.sinc_zero,
      Complex.ofReal_one]
  · rw [manuscript_complex_sinc_nonzero (Complex.ofReal_ne_zero.mpr h), Real.sinc_of_ne_zero h,
      Complex.ofReal_div, Complex.ofReal_sin]

public theorem manuscript_complex_sinc_real_norm_le_one (x : ℝ) :
    ‖manuscript_complex_sinc (x : ℂ)‖ ≤ 1 := by
  rw [manuscript_complex_sinc_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_sinc_le_one x

end TuranConvex
