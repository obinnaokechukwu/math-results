module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TuranConvex.CompareShapeVariationManuscriptUnitConeBindingExpandedSphereBody

public section
open MeasureTheory Set Metric

namespace TuranConvex

/-- The manuscript's literal normalized stock sphere measure. The proof is only
the definitional seam to the already proved exact exposed-body theorem. -/
theorem compareShapeVariation_manuscriptUnitConeBinding_literalToSphere
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 0 < Module.finrank ℝ E)
    (A : Set (sphere (0:E) 1)) (hA : MeasurableSet A) :
    μ {x : E | ∃ θ ∈ A, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ x = r • (θ:E)} =
      μ (closedBall (0:E) 1) * ((μ.toSphere univ)⁻¹ • μ.toSphere) A :=
  compareShapeVariation_manuscriptUnitConeBinding_expandedSphereBody μ hd A hA

end TuranConvex
