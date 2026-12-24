module
public import TuranConvex.PublishedStatementSurface
public import TuranConvex.PlanarStarStrictConvex
import all TuranConvex.Interface

public section

namespace TuranPublished
theorem planarStarBody_strictConvex : StrictConvex ℝ planarStarBody := by
  exact TuranConvex.planarStarBody_strictConvex
end TuranPublished
