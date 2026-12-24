module
public import TuranConvex.ManuscriptActualNormalizedGoodLineRealL1AE
public import Mathlib.MeasureTheory.Integral.IntegrableOn

open MeasureTheory Set Metric
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_actual_divided_ray_energy_ae
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : E → ℂ) (hF : Integrable F μ) (he : Function.Even F)
    (h : sphere (0 : E) 1 → ℝ) (hh : ∀ θ, 0 < h θ) (d : ℕ)
    (hdim : Module.finrank ℝ E - 1 = d) :
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    ∀ᵐ θ : sphere (0 : E) 1 ∂σ,
      Function.Even (fun t : ℝ => (F ((t / h θ) • (θ : E))).re) ∧
        IntegrableOn (fun t : ℝ => t^d * (F ((t / h θ) • (θ : E))).re) (Ioi 0) := by
  intro ν σ
  have H := manuscript_integrable_actual_normalized_polar_line_real_ae μ F hF h hh
  rw [hdim] at H
  have H' : ∀ᵐ θ : sphere (0 : E) 1 ∂σ,
      IntegrableOn (fun t : ℝ => t^d * (F (((h θ)⁻¹*t) • (θ : E))).re)
        (Ioi 0) volume := H
  filter_upwards [H'] with θ hw
  refine ⟨?_, IntegrableOn.congr_fun hw ?_ measurableSet_Ioi⟩
  · intro t
    change (F (((-t)/h θ) • (θ : E))).re = (F ((t/h θ) • (θ : E))).re
    rw [neg_div, neg_smul, he ((t/h θ) • (θ : E))]
  · intro t _
    change t^d * (F (((h θ)⁻¹*t) • (θ : E))).re = t^d * (F ((t/h θ) • (θ : E))).re
    rw [div_eq_mul_inv, mul_comm t (h θ)⁻¹]

end TuranConvex
