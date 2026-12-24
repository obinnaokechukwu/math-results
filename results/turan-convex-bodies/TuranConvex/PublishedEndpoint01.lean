module
public import TuranConvex.PublishedStatementSurface
public import TuranConvex.CreasedGenericDensity
import all TuranConvex.Interface
import all TuranConvex.PhysicalPositiveBoundary
import all TuranConvex.RegularLevelNormal
import all TuranConvex.SymmetricVPolytope

public section

namespace TuranPublished
open Filter
open scoped ContDiff Topology
theorem isOpen_dense_turanStrictLocus {d : ℕ} (hd : 2 ≤ d) :
    IsOpen (turanStrictLocus d) ∧ Dense (turanStrictLocus d) := by
  exact TuranConvex.isOpen_dense_turanStrictLocus hd

theorem dense_strict_regular_subclasses {d : ℕ} (hd : 2 ≤ d) :
    Dense (turanStrictLocus d ∩ {K | HasPhysicalPositiveCurvatureBoundary K}) ∧
      Dense (turanStrictLocus d ∩ {K | IsSymmetricVPolytope K}) := by
  exact TuranConvex.dense_strict_regular_subclasses hd
end TuranPublished
