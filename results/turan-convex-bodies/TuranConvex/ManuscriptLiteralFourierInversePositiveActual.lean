module
public import TuranConvex.ManuscriptLiteralFourierActualLpEquiv
public import TuranConvex.ManuscriptLiteralFourierInverseActualDomain
import TuranConvex.ManuscriptLiteralFourierInverseRealTestPair
import TuranConvex.ManuscriptLiteralFourierInversePositiveFromTests

open MeasureTheory

namespace TuranConvex

public theorem manuscript_literalFourier_actual_Lp2_inverse_rep
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : Integrable f) (hfp : MemLp f 2 volume) :
    (manuscript_literalFourier_actual_Lp2_equiv d).symm (hfp.toLp f) =ᵐ[volume]
      (fun x => (↑((Real.sqrt ((2*Real.pi)^d))⁻¹) : ℂ) *
        ∫ ξ, Complex.exp ((↑(inner ℝ ξ x) : ℂ) * Complex.I) * f ξ) :=
  manuscript_literal_inverse_positive_from_real_tests ((Real.sqrt ((2*Real.pi)^d))⁻¹) f _
    (manuscript_literal_normalized_inverse_candidate_memLp_actual f hf hfp)
    (manuscript_literal_inverse_real_test_pair (manuscript_literalFourier_actual_Lp2_isometry d)
      ((Real.sqrt ((2*Real.pi)^d))⁻¹) (manuscript_literalFourier_actual_Lp2_isometry_rep d)
      f hf hfp _ (manuscript_literalFourier_actual_Lp2_isometry_apply_equiv_symm d (hfp.toLp f)))

end TuranConvex
