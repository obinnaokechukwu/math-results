module
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TuranConvex.ManuscriptBoasKacRealLineFourierInversionAE
import TuranConvex.ManuscriptBoasKacRealLinePositivePhaseContinuity

open MeasureTheory

namespace TuranConvex

public theorem manuscript_actual_real_line_literal_fourier_inversion_everywhere
    (f W : ℝ → ℂ) (hfc : Continuous f) (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume)
    (hW₁ : Integrable W) (hW₂ : MemLp W 2 volume)
    (hW : ∀ t : ℝ, W t = ∫ s : ℝ,
      f s * Complex.exp ((-(s*t) : ℝ) * Complex.I)) :
    ∀ s : ℝ, f s = (↑((2*Real.pi)⁻¹) : ℂ) *
      ∫ t : ℝ, W t * Complex.exp ((t*s : ℝ) * Complex.I) :=
  congrFun ((hfc.ae_eq_iff_eq volume
    (continuous_const.mul (manuscript_actual_real_line_positive_phase_continuous W hW₁))).1
    (manuscript_actual_real_line_literal_fourier_inversion_ae f W hf₁ hf₂ hW₁ hW₂ hW))

end TuranConvex
