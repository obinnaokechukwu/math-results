module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory

namespace TuranLiteralPoisson

@[expose] public noncomputable def poissonCoordinates (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm

public theorem poissonCoordinates_measurePreserving (d : ℕ) :
    MeasurePreserving (poissonCoordinates d) volume volume := by
  exact EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
end TuranLiteralPoisson
