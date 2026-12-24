module
public import TuranConvex.ManuscriptCompactScalarDensityUnitMeasureRescaling
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import TuranConvex.ManuscriptScalarFourierCompactDensitySeries

open MeasureTheory Set FormalMultilinearSeries
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_compact_scalar_profile_analytic
    (ρ : ℝ → ℂ) (q : ℝ) (hq : 0 < q) (hρ : Integrable ρ)
    (hS : Function.support ρ ⊆ Icc (-q) q) :
    AnalyticAt ℝ (manuscript_scalar_negative_fourier ρ) 0 := by
  obtain ⟨μ,f,hf,hUnit,hNorm,hFourier⟩ :=
    manuscript_compact_scalar_density_unit_measure_rescaling ρ q hq hρ hS
  let L : ℝ →L[ℝ] ℂ := q • Complex.ofRealCLM
  let F := fun z : ℂ => ∫ x, f x * Complex.exp (((-(x : ℂ)) * Complex.I) * z) ∂μ
  let c := manuscript_scalar_fourier_moment_coefficient μ f
  have hL (t : ℝ) : L t = ((q*t : ℝ) : ℂ) := by
    change q • Complex.ofRealCLM t = _
    rw [Complex.ofRealCLM_apply,Complex.real_smul,Complex.ofReal_mul]
  have hLine : manuscript_scalar_negative_fourier ρ = F ∘ L := by
    funext t
    exact (hFourier t).trans (congrArg F (hL t).symm)
  have hSeries : HasFPowerSeriesOnBall F (ofScalars ℂ c) 0 ⊤ :=
    (manuscript_scalar_fourier_compact_density_series μ f hf hUnit).2
  have hRestr : HasFPowerSeriesOnBall F ((ofScalars ℂ c).restrictScalars ℝ) (L 0) ⊤ := by
    rw [map_zero]
    exact hSeries.restrictScalars
  rw [hLine]
  exact hRestr.compContinuousLinearMap.hasFPowerSeriesAt.analyticAt

end TuranConvex
