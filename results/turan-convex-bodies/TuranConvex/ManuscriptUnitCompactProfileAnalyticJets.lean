module
public import TuranConvex.ManuscriptScalarCompactDensityRealJetBound
import TuranConvex.ManuscriptScalarFourierCompactDensitySeries

open MeasureTheory Set FormalMultilinearSeries
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_unit_compact_profile_analytic_jets
    (ρ : ℝ → ℂ) (hρ : Integrable ρ) (hS : Function.support ρ ⊆ Icc (-1) 1) :
    AnalyticAt ℝ (manuscript_scalar_negative_fourier ρ) 0 ∧
      ∀ n, ‖iteratedDeriv n (manuscript_scalar_negative_fourier ρ) 0‖ ≤
        ∫ s, ‖ρ s‖ := by
  obtain ⟨μ,f,hf,hUnit,hNorm,hFourier⟩ :=
    manuscript_compact_scalar_density_unit_measure_rescaling ρ 1 zero_lt_one hρ hS
  let L := Complex.ofRealCLM
  let F := fun z : ℂ => ∫ x, f x * Complex.exp (((-(x : ℂ)) * Complex.I) * z) ∂μ
  let c := manuscript_scalar_fourier_moment_coefficient μ f
  have hLine : manuscript_scalar_negative_fourier ρ = F ∘ L := by
    funext t
    have H := hFourier t
    rw [one_mul] at H
    exact H
  have hSeries : HasFPowerSeriesOnBall F (ofScalars ℂ c) 0 ⊤ :=
    (manuscript_scalar_fourier_compact_density_series μ f hf hUnit).2
  have hRestr : HasFPowerSeriesOnBall F ((ofScalars ℂ c).restrictScalars ℝ) (L 0) ⊤ := by
    rw [map_zero]
    exact hSeries.restrictScalars
  constructor
  · rw [hLine]
    exact hRestr.compContinuousLinearMap.hasFPowerSeriesAt.analyticAt
  · intro n
    simpa only [one_pow,one_mul] using
      manuscript_scalar_compact_density_real_jet_bound ρ 1 zero_lt_one hρ hS n

end TuranConvex
