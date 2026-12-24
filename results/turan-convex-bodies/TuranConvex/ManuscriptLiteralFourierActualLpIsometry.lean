module
public import TuranConvex.ManuscriptNormalizedLiteralFourierLpExtension
public import TuranConvex.ManuscriptLiteralFourierMemLpActual
import TuranConvex.CompareShapeVariationManuscriptLiteralFourierParseval

open MeasureTheory

namespace TuranConvex

public noncomputable def manuscript_literalFourier_actual_Lp2_isometry
    (d : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  manuscript_normalized_literalFourier_Lp2_extension d
    (@manuscript_literal_Fourier_memLp_actual d)
    (fun f h₁ h₂ => (compareShapeVariation_manuscriptLiteralFourier_parseval f h₁ h₂).2)

public theorem manuscript_literalFourier_actual_Lp2_isometry_rep
    (d : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (hg₁ : Integrable g) (hg₂ : MemLp g 2 volume) :
    manuscript_literalFourier_actual_Lp2_isometry d (hg₂.toLp g) =ᵐ[volume]
      (fun x => (↑((Real.sqrt ((2*Real.pi)^d))⁻¹) : ℂ) *
        compareShapeVariation_manuscriptLiteralFourier g x) :=
  manuscript_normalized_literalFourier_Lp2_extension_rep d
    (@manuscript_literal_Fourier_memLp_actual d)
    (fun f h₁ h₂ => (compareShapeVariation_manuscriptLiteralFourier_parseval f h₁ h₂).2)
    g hg₁ hg₂

end TuranConvex
