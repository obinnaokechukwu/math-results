module
public import TuranConvex.ManuscriptScalarLiteralReproductionSupFromL1
public import TuranConvex.ManuscriptScalarWeightedTailReproductionAbsorption
import TuranConvex.ManuscriptExplicitTailRadiusSmall

open MeasureTheory

namespace TuranConvex

public theorem manuscript_weighted_reproduction_tail_from_proof_operands
    (d : ℕ) (R k : ℝ → ℂ) (B : ℝ) (hB : 0 ≤ B) (hR : Integrable R)
    (hW : Integrable (fun t : ℝ => |t|^d * ‖R t‖))
    (hK : ∀ t : ℝ, ‖k t‖ ≤ B)
    (hRep : ∀ t : ℝ, (∫ y : ℝ, R (t-y) * k y) = R t) :
    let δ := 1 / (4 * (B+1))
    (∫ x : ℝ, ‖R x‖) ≤ (2 / δ^d) * (∫ x : ℝ, |x|^d * ‖R x‖) := by
  intro δ
  have H : 0 < δ ∧ 2*δ*B ≤ 1/2 := manuscript_explicit_tail_radius_small B hB
  exact manuscript_scalar_weighted_tail_reproduction_absorption R d B δ H.1 H.2 hR hW
    (manuscript_scalar_literal_reproduction_sup_from_L1 R k hR B hK hRep)

end TuranConvex
