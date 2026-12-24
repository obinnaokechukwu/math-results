module
public import TuranConvex.LiteralFourierCrossParseval
public import TuranConvex.LiteralFourierManuscriptCrossNormalizationCore

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_literal_normalized_real_cross
    {d : ℕ} (U Q : EuclideanSpace ℝ (Fin d) → ℂ)
    (hU : Integrable U) (hQ : Integrable Q) (hU₂ : MemLp U 2 volume) (hQ₂ : MemLp Q 2 volume)
    (b : ℝ) (hb : b ≠ 0) :
    let F := compareShapeVariation_manuscriptLiteralFourier U
    let G := compareShapeVariation_manuscriptLiteralFourier Q
    (b * ((2 * Real.pi)^d)⁻¹) *
      (∫ ξ, (Complex.ofReal (b⁻¹) * F ξ * conj (Complex.ofReal (b⁻¹) * G ξ)).re) =
      b⁻¹ * ∫ x, (U x * conj (Q x)).re :=
  let I := literalFourier_cross_parseval U Q hU hQ hU₂ hQ₂
  manuscript_normalize_real_cross_integral U Q
    (compareShapeVariation_manuscriptLiteralFourier U)
    (compareShapeVariation_manuscriptLiteralFourier Q) I.1 I.2.1
    (((2 * Real.pi)^d)⁻¹) I.2.2 b hb

end TuranConvex
