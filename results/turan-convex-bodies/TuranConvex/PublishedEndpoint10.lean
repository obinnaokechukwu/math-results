module
public import TuranConvex.PublishedStatementSurface
public import TuranConvex.PolarDefect
import all TuranConvex.Interface

public section

namespace TuranPublished
open MeasureTheory
open scoped BigOperators ENNReal Matrix.Norms.Elementwise MatrixOrder
theorem polarDelta_eq_zero_iff_centeredEllipsoid {d : ℕ} (hd : 0 < d)
    (K : SymmetricBody d) :
    polarDelta K = 0 ↔ IsCenteredEllipsoid K := by
  exact TuranConvex.polarDelta_eq_zero_iff_centeredEllipsoid hd K
end TuranPublished
