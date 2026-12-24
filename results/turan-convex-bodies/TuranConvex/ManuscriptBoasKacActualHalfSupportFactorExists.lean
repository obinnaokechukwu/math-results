module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TuranConvex.ManuscriptBoasKacActualCompactProfileMeshApproximants
import TuranConvex.ManuscriptBoasKacActualRestrictedFourierFactorLimit
import TuranConvex.ManuscriptBoasKacActualFactorPhaseNormalization

open MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace TuranConvex

public theorem manuscript_boaskac_actual_half_support_literal_factor_exists
    (φ : ℝ → ℂ) (W : ℝ → ℝ)
    (hφC : Continuous φ) (hWC : Continuous W) (hW0 : W 0 = 1)
    (hZ : ∀ s : ℝ, 2 ≤ |s| → φ s = 0)
    (hHerm : ∀ s : ℝ, φ (-s) = conj (φ s))
    (hPD : ∀ (N : ℕ) (s : Fin N → ℝ) (v : Fin N → ℂ),
      0 ≤ (∑ i : Fin N, ∑ j : Fin N, v i * conj (v j) * φ (s i - s j)).re)
    (hLine : ∀ t : ℝ, (W t : ℂ) = ∫ s : ℝ, φ s * Complex.exp ((-(s*t) : ℝ) * Complex.I)) :
    ∃ g : ℝ → ℂ, Function.support g ⊆ Icc (-1) 1 ∧ Integrable g ∧ MemLp g 2 volume ∧
      (∫ s : ℝ, g s) = 1 ∧
      ∀ t : ℝ, ‖∫ s : ℝ, g s * Complex.exp ((-(s*t) : ℝ) * Complex.I)‖^2 = W t := by
  obtain ⟨u,R,hR,hApprox⟩ := manuscript_boaskac_actual_mesh_fourier_approximants_restricted
    φ W hφC hZ hHerm hPD hLine
  obtain ⟨g,hSupp,h₁,h₂,hW⟩ := manuscript_boaskac_actual_restricted_fourier_sequence_limit_factor
    u R hR W hWC hApprox
  exact manuscript_boaskac_actual_factor_phase_normalization W hW0 g hSupp h₁ h₂ hW

end TuranConvex
