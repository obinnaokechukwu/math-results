module
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

public section
open MeasureTheory

namespace TuranConvex

/-- The actual manuscript's physical Euclidean volume is preserved by any
real linear isometry, before passing to the sphere. -/
theorem compareShapeVariation_manuscriptEuclideanVolume_isometry
    (d : ℕ) (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving Q
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  LinearIsometryEquiv.measurePreserving Q

end TuranConvex
