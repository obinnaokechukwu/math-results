module
public import TuranConvex.PublishedStatementSurface
public import TuranConvex.PlanarUpperCertificate
import all TuranConvex.Interface

public section

namespace TuranPublished
open MeasureTheory
open scoped Pointwise ENNReal
theorem planarStar_explicit_ratio_interval :
    let R := turanConstant ((2 : ℝ) • planarStarBody) / (volume planarStarBody).toReal
    1 + 5 / 10^45 < R ∧ R < 1.02081 := by
  exact TuranConvex.planarStar_explicit_ratio_interval
end TuranPublished
