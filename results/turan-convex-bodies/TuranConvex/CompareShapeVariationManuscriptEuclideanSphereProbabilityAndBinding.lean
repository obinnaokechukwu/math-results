module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TuranConvex.CompareShapeVariationManuscriptUnitConeBindingLiteralToSphere

public section
open MeasureTheory Set Metric
open scoped ENNReal

namespace TuranConvex

/-- Literal Euclidean volume and the exact normalized stock angular measure
appearing in Interface.unitSphereHaarProb. No auxiliary angular law. -/
theorem compareShapeVariation_manuscriptEuclideanSphereProbabilityAndBinding
    (d : ℕ) (hd : 0 < d) :
    let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
    let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
    IsProbabilityMeasure σ ∧
      ∀ A : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1), MeasurableSet A →
        μ {x : EuclideanSpace ℝ (Fin d) | ∃ θ ∈ A, ∃ r : ℝ,
          0 < r ∧ r ≤ 1 ∧ x = r • (θ : EuclideanSpace ℝ (Fin d))} =
          μ (closedBall 0 1) * σ A := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
  let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
  change IsProbabilityMeasure σ ∧
    ∀ A : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1), MeasurableSet A →
      μ {x : EuclideanSpace ℝ (Fin d) | ∃ θ ∈ A, ∃ r : ℝ,
        0 < r ∧ r ≤ 1 ∧ x = r • (θ : EuclideanSpace ℝ (Fin d))} =
        μ (closedBall 0 1) * σ A
  have hdE : 0 < Module.finrank ℝ E := by
    change 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d))
    rwa [finrank_euclideanSpace_fin]
  have : Nontrivial E := Module.finrank_pos_iff.mp hdE
  have : NeZero μ.toSphere := ⟨Measure.toSphere_ne_zero μ⟩
  have hProb : IsProbabilityMeasure σ := by
    change IsProbabilityMeasure ((μ.toSphere univ)⁻¹ • μ.toSphere)
    infer_instance
  exact ⟨hProb, fun A hA =>
    compareShapeVariation_manuscriptUnitConeBinding_literalToSphere μ hdE A hA⟩

end TuranConvex
