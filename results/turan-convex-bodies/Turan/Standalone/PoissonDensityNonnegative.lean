module
public import Turan.Standalone.PoissonEuclideanDensity

open MeasureTheory
open scoped BigOperators

namespace TuranLiteralPoisson

public theorem unitDensity_nonnegative {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ unitDensity x := by
  unfold unitDensity
  exact Finset.prod_nonneg fun i _ =>
    div_nonneg (one_div_nonneg.mpr (add_nonneg zero_le_one (sq_nonneg (x i))))
      Real.pi_pos.le

end TuranLiteralPoisson
