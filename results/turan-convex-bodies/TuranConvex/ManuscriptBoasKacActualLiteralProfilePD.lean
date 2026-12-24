module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TuranConvex.ManuscriptBoasKacRealLinePointwiseFourierInversion
import TuranConvex.ManuscriptBoasKacLineInverseToeplitz

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace TuranConvex

public theorem manuscript_actual_literal_profile_positive_definite_from_spectrum
    (φ : ℝ → ℂ) (W : ℝ → ℝ) (hφC : Continuous φ)
    (hφ₁ : Integrable φ) (hφ₂ : MemLp φ 2 volume)
    (hW₁ : Integrable W) (hWc₁ : Integrable (fun t => (W t : ℂ)))
    (hWc₂ : MemLp (fun t => (W t : ℂ)) 2 volume) (hWnon : ∀ t, 0 ≤ W t)
    (hFourier : ∀ t : ℝ, (W t : ℂ) = ∫ s : ℝ, φ s * Complex.exp ((-(s*t) : ℝ) * Complex.I))
    (N : ℕ) (s : Fin N → ℝ) (v : Fin N → ℂ) :
    0 ≤ (∑ i : Fin N, ∑ j : Fin N, v i * conj (v j) * φ (s i - s j)).re := by
  have hInv := manuscript_actual_real_line_literal_fourier_inversion_everywhere
    φ (fun t => (W t : ℂ)) hφC hφ₁ hφ₂ hWc₁ hWc₂ hFourier
  refine manuscript_projected_inverse_fourier_nonnegative_toeplitz φ W hW₁ hWnon
    ((2*Real.pi)⁻¹) (inv_nonneg.mpr (mul_nonneg zero_le_two Real.pi_pos.le)) ?_ N s v
  intro t
  refine (hInv t).trans (congrArg (fun z : ℂ => (↑((2*Real.pi)⁻¹) : ℂ) * z) ?_)
  exact integral_congr_ae (ae_of_all volume fun r =>
    mul_comm (W r : ℂ) (Complex.exp ((r*t : ℝ) * Complex.I)))

end TuranConvex
