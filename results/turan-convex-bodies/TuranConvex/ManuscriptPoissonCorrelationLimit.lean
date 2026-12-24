module
public import TuranConvex.CompareShapeVariationLiteralAutocorrelationL2Bound
public import TuranConvex.CompareShapeVariationLiteralAutocorrelationL2Continuous
public import TuranConvex.CompareShapeVariationLiteralNormalizedApproxIdentity

open Filter MeasureTheory
open scoped Topology

namespace TuranConvex

public theorem manuscript_correlation_dilation_zero_implies_ae_zero
    {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : Integrable φ) (hφ₀ : ∀ x, 0 ≤ φ x) (hφ₁ : (∫ x, φ x) = 1)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : MemLp f 2 volume)
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (ha₀ : Tendsto a atTop (𝓝 0))
    (hzero : ∀ n, (∫ x, (((a n)^d)⁻¹ * φ ((a n)⁻¹ • x)) •
      compareShapeVariation_literalAutocorrelation f x) = 0) :
    f =ᵐ[volume] 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let H := compareShapeVariation_literalAutocorrelation f
  let B : ℝ := ∫ x : E, ‖f x‖^2
  have hH : Continuous H := compareShapeVariation_literalAutocorrelation_l2_continuous f hf
  have hnorm : H 0 = (B : ℂ) ∧ ∀ t, ‖H t‖ ≤ B :=
    compareShapeVariation_literalAutocorrelation_l2_bound f hf
  let u (n : ℕ) : ℂ := ∫ x, (((a n)^d)⁻¹ * φ ((a n)⁻¹ • x)) • H x
  have hlim : Tendsto u atTop (𝓝 (H 0)) :=
    compareShapeVariation_literalKernel_approxIdentity φ hφ hφ₀ hφ₁ H
      hH.stronglyMeasurable hH.continuousAt B hnorm.2 a ha ha₀
  have hz : u = (fun _ : ℕ => (0 : ℂ)) := funext hzero
  have hlim₀ : Tendsto u atTop (𝓝 (0 : ℂ)) := hz.symm ▸ tendsto_const_nhds
  have hH₀ : H 0 = 0 := tendsto_nhds_unique hlim hlim₀
  have hB : B = 0 := Complex.ofReal_eq_zero.mp (hnorm.1.symm.trans hH₀)
  have hfi : Integrable (fun x : E => ‖f x‖^2) :=
    MemLp.integrable_norm_pow (p := (2 : ℕ)) hf (by decide)
  have hsq : (fun x : E => ‖f x‖^2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg ‖f x‖) hfi).mp hB
  filter_upwards [hsq] with x hx
  change ‖f x‖ ^ 2 = (0 : ℝ) at hx
  change f x = (0 : ℂ)
  exact norm_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hx)

end TuranConvex
