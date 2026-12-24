module
public import TuranConvex.LiteralFourierManuscriptPolarChart
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

open MeasureTheory Set Metric
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_polar_ae_integrable_positive_weighted_line
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℂ) (hf : Integrable f μ) :
    ∀ᵐ θ : sphere (0 : E) 1 ∂μ.toSphere,
      IntegrableOn (fun r : ℝ => r^(Module.finrank ℝ E - 1) • f (r • (θ : E))) (Ioi 0) := by
  let n := Module.finrank ℝ E - 1
  let ρ := Measure.volumeIoiPow n
  let I := Ioi (0 : ℝ)
  let μ₀ : Measure I := (volume : Measure ℝ).comap Subtype.val
  have hA := (manuscript_physical_polar_integral μ f hf).1
  have hFib : ∀ᵐ θ : sphere (0 : E) 1 ∂μ.toSphere,
      Integrable (fun r : I => f ((r : ℝ) • (θ : E))) ρ := hA.prod_right_ae
  filter_upwards [hFib] with θ hθ
  let w := fun r : I => Real.toNNReal ((r : ℝ)^n)
  have hw : Measurable w := (measurable_subtypeVal.pow_const n).real_toNNReal
  have hW : Integrable (fun r : I => f ((r : ℝ) • (θ : E))) (μ₀.withDensity fun r => (w r : ℝ≥0∞)) := by
    simpa only [μ₀, ρ, Measure.volumeIoiPow, w, ENNReal.ofReal] using hθ
  apply (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).2
  refine ((integrable_withDensity_iff_integrable_coe_smul hw).1 hW).congr ?_
  exact ae_of_all _ fun r => by
    change (w r : ℝ) • f ((r : ℝ) • (θ : E)) = (r : ℝ)^n • f ((r : ℝ) • (θ : E))
    rw [Real.coe_toNNReal _ (pow_nonneg r.property.le _)]

end TuranConvex
