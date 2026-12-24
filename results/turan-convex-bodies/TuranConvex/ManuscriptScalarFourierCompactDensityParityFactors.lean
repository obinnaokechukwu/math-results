module
public import TuranConvex.ManuscriptScalarFourierCompactDensitySeries
import TuranConvex.ManuscriptScalarParitySeries
import Mathlib.Analysis.Analytic.ChangeOrigin

open MeasureTheory Set
open scoped ENNReal
open FormalMultilinearSeries

namespace TuranConvex

/-- Actual even and odd one-variable Fourier factors with the manuscript
carrier and sign. The odd equality is valid at zero with no division. -/
public theorem manuscript_scalar_fourier_compact_density_parity_factors
    (μ : Measure ℝ) (ρ : ℝ → ℂ) (hρ : Integrable ρ μ)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ 1) :
    let f := fun z : ℂ => ∫ x, ρ x * Complex.exp (((-(x:ℂ))*Complex.I)*z) ∂μ
    let c := manuscript_scalar_fourier_moment_coefficient μ ρ
    ((∀ z, f (-z) = f z) →
      (∀ w : ℂ, f w = ofScalarsSum (E := ℂ) (fun n => c (2*n)) (w^2)) ∧
      AnalyticOnNhd ℂ (ofScalarsSum (E := ℂ) (fun n => c (2*n))) univ) ∧
    ((∀ z, f (-z) = -f z) →
      (∀ w : ℂ, f w = w * ofScalarsSum (E := ℂ) (fun n => c (2*n+1)) (w^2)) ∧
      AnalyticOnNhd ℂ (ofScalarsSum (E := ℂ) (fun n => c (2*n+1))) univ) := by
  let f := fun z : ℂ => ∫ x, ρ x * Complex.exp (((-(x:ℂ))*Complex.I)*z) ∂μ
  let c := manuscript_scalar_fourier_moment_coefficient μ ρ
  have hseries := manuscript_scalar_fourier_compact_density_series μ ρ hρ hsupp
  have hrad : (ofScalars ℂ c).radius = ⊤ :=
    (manuscript_scalar_fourier_moment_radius_top μ ρ hρ hsupp).2
  have h0 : HasFPowerSeriesAt f (ofScalars ℂ c) 0 := hseries.2.hasFPowerSeriesAt
  have hParity := manuscript_scalar_series_forbidden_coefficients f c h0
  have hEntire (k : ℕ) : AnalyticOnNhd ℂ (ofScalarsSum (E := ℂ) (fun n => c (2*n+k))) univ := by
    have h := (ofScalars ℂ (fun n => c (2*n+k))).analyticOnNhd
    rw [manuscript_scalar_series_reindex_radius_top c hrad k, Metric.eball_top] at h
    exact h
  constructor
  · intro he
    refine ⟨fun w => ?_, ?_⟩
    · exact (hseries.1 w).trans
        ((manuscript_scalar_series_parity_reindex c hrad w).1 (hParity.1 he))
    · simpa only [Nat.add_zero] using hEntire 0
  · intro ho
    exact ⟨fun w => (hseries.1 w).trans
      ((manuscript_scalar_series_parity_reindex c hrad w).2 (hParity.2 ho)), hEntire 1⟩

end TuranConvex
