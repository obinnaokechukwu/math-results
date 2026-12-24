module
public import TuranConvex.ManuscriptLiteralFourierInverseCandidateDomain
public import TuranConvex.ManuscriptLiteralFourierMemLpActual

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_literal_normalized_inverse_candidate_memLp_actual
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    MemLp (fun x => (↑((Real.sqrt ((2*Real.pi)^d))⁻¹) : ℂ) *
      conj (compareShapeVariation_manuscriptLiteralFourier (fun ξ => conj (f ξ)) x)) 2 volume :=
  manuscript_literal_normalized_inverse_candidate_memLp f
    (manuscript_literal_Fourier_memLp_actual (fun ξ => conj (f ξ))
      (manuscript_integrable_conj h₁) (manuscript_Lp2_conj_memLp h₂))

end TuranConvex
