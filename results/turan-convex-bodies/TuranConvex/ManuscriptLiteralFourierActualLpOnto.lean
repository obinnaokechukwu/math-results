module
public import TuranConvex.ManuscriptLiteralFourierActualLpIsometry
import TuranConvex.ManuscriptLiteralFourierOntoFromProviders
import TuranConvex.ManuscriptLpTwoClosedRangeOrthogonalResidual
import Turan.Standalone.PoissonActualForwardOrthogonalityZero

open MeasureTheory

namespace TuranConvex

public theorem manuscript_literalFourier_actual_Lp2_surjective (d : ℕ) :
    Function.Surjective (manuscript_literalFourier_actual_Lp2_isometry d) := by
  let C : ℝ := (2 * Real.pi)^d
  let c : ℂ := ↑((Real.sqrt C)⁻¹)
  have hC : 0 < C := pow_pos (mul_pos zero_lt_two Real.pi_pos) d
  have hc : c ≠ 0 := fun h => (inv_ne_zero (Real.sqrt_pos.2 hC).ne')
    (Complex.ofReal_eq_zero.mp h)
  let T := manuscript_literalFourier_actual_Lp2_isometry d
  exact manuscript_literal_forward_isometry_surjective_from_projector_and_test_zero d
    (@TuranLiteralPoisson.manuscript_literal_forward_test_orthogonality_implies_ae_zero d)
    T (manuscript_Lp2_closed_isometry_range_orthogonal_residual T) c hc
    (manuscript_literalFourier_actual_Lp2_isometry_rep d)

end TuranConvex
