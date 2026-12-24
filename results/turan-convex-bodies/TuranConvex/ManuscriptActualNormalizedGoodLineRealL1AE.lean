module
public import TuranConvex.ManuscriptPolarAEIntegrablePositiveWeightedLine
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TuranConvex.ManuscriptWeightedPositiveRayDilationIntegrable

open MeasureTheory Set Metric
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_integrable_actual_normalized_polar_line_real_ae
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (A : E → ℂ) (hA : Integrable A μ)
    (h : sphere (0 : E) 1 → ℝ) (hh : ∀ θ, 0 < h θ) :
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    ∀ᵐ θ : sphere (0 : E) 1 ∂σ,
      IntegrableOn (fun t : ℝ =>
        t^(Module.finrank ℝ E - 1) * (A (((h θ)⁻¹*t) • (θ : E))).re) (Ioi 0) := by
  intro ν σ
  have hR := manuscript_polar_ae_integrable_positive_weighted_line μ A hA
  refine Measure.ae_smul_measure (μ := ν) ?_ ((ν univ)⁻¹)
  filter_upwards [hR] with θ hθ
  have hD := manuscript_weighted_positive_ray_dilation_integrable
    (Module.finrank ℝ E - 1) (h θ) (hh θ) (fun r : ℝ => A (r • (θ : E))) hθ
  have H : IntegrableOn (fun t : ℝ =>
      (((t^(Module.finrank ℝ E - 1)) : ℝ) • A (((h θ)⁻¹*t) • (θ : E))).re) (Ioi 0) :=
    Complex.reCLM.integrable_comp hD
  refine IntegrableOn.congr_fun H ?_ measurableSet_Ioi
  intro t _
  change (((t^(Module.finrank ℝ E - 1)) : ℝ) •
    A (((h θ)⁻¹*t) • (θ : E))).re =
      t^(Module.finrank ℝ E - 1) * (A (((h θ)⁻¹*t) • (θ : E))).re
  rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end TuranConvex
