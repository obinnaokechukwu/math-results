module
public import TuranConvex.PublishedStatementSurface
public import TuranConvex.PolarVolumeEquality
import all TuranConvex.Interface

public section

namespace TuranPublished
open MeasureTheory
open scoped Pointwise
theorem turan_polar_volume_bounds_eq_of_centeredEllipsoid {d : ℕ} (hd : 0 < d)
    (K : SymmetricBody d) (hK : IsCenteredEllipsoid K) :
    let S := (K.val : Set (Ambient d))
    let T := turanConstant ((2 : ℝ) • S)
    let b := polarUnitBallVolume d
    (volume S).toReal = T ∧
      T = b^2 / (((volume : Measure (Ambient d)).real (euclideanPolarBody K)) *
        (1 + polarDelta K)) := by
  exact TuranConvex.turan_polar_volume_bounds_eq_of_centeredEllipsoid hd K hK

theorem santalo_deficit_with_polarDelta {d : ℕ} (hd : 0 < d) (K : SymmetricBody d) :
    let S := (K.val : Set (Ambient d))
    let P := (volume S).toReal *
      (volume : Measure (Ambient d)).real (euclideanPolarBody K)
    P * polarDelta K ≤ (polarUnitBallVolume d)^2 - P := by
  exact TuranConvex.santalo_deficit_with_polarDelta hd K
end TuranPublished
