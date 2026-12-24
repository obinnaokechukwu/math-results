module
public import TuranConvex.ContinuousIntegralProductBilinear
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TuranConvex.CompareShapeVariationManuscriptEuclideanSphereProbabilityAndBinding
public import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set Metric
open scoped ENNReal

namespace TuranConvex

/-- Literal manuscript sphere Haar normalized exactly as in the original
proof, with an anisotropic continuous integral bilinear form. -/
public theorem actual_sphere_continuous_integral_product_bilinear
    (d : ℕ) (hd : 0<d) :
    let E := EuclideanSpace ℝ (Fin d)
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
    ∃ B : C(S,ℝ) →ₗ[ℝ] C(S,ℝ) →ₗ[ℝ] ℝ,
      (∀ f g, B f g = ∫ θ, f θ*g θ ∂σ) ∧
      (∀ f g, B f g=B g f) ∧
      (∀ f : C(S,ℝ), f≠0 → 0<B f f) := by
  intro E S μ σ
  have hP := compareShapeVariation_manuscriptEuclideanSphereProbabilityAndBinding d hd
  have : IsProbabilityMeasure σ := hP.1
  have hdim : 0 < Module.finrank ℝ E := by
    change 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d))
    rwa [finrank_euclideanSpace_fin]
  have : Nontrivial E := Module.finrank_pos_iff.mp hdim
  have : Measure.IsOpenPosMeasure σ :=
    Measure.isOpenPosMeasure_smul μ.toSphere (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  exact continuous_integral_product_bilinear σ

end TuranConvex
