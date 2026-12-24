module
public import TuranConvex.PublishedStatementSurface
public import TuranConvex.ActualPolarUpper
import all TuranConvex.Interface

public section

namespace TuranPublished
open MeasureTheory
open scoped Pointwise ComplexOrder ENNReal
theorem turan_polar_volume_bounds {d : ℕ} (hd : 0 < d) (K : SymmetricBody d) :
    let S := (K.val : Set (Ambient d))
    let T := turanConstant ((2 : ℝ) • S)
    let b := polarUnitBallVolume d
    (volume S).toReal ≤ T ∧
      T ≤ b^2 / (((volume : Measure (Ambient d)).real (euclideanPolarBody K)) * (1 + polarDelta K)) := by
  exact TuranConvex.turan_polar_volume_bounds hd K
end TuranPublished
