module
public import TuranConvex.CompareShapeVariationLiteralSphereIsometryMeasurePreserving
public import TuranConvex.CompareShapeVariationManuscriptEuclideanVolumeIsometry

public section
open MeasureTheory Metric Set
open scoped ENNReal

namespace TuranConvex

theorem compareShapeVariation_manuscriptEuclideanSphere_isometry
    (d : ℕ) (hd : 0 < d)
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
    let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
    MeasurePreserving (compareShapeVariation_sphereIsometry Q) σ σ := by
  exact compareShapeVariation_literalSphereIsometry_measurePreserving volume
    (by simpa only [finrank_euclideanSpace_fin] using hd) Q
    (compareShapeVariation_manuscriptEuclideanVolume_isometry d Q)

end TuranConvex
