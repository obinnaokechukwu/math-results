module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
import TuranConvex.LiteralFourierManuscriptBallPolynomialSpectralDomain
import TuranConvex.ManuscriptLiteralNormalizedProfileParseval
import TuranConvex.ManuscriptBallPolynomialLiteralFourierRadial

open MeasureTheory Set Metric
namespace TuranConvex

/-- Exact one-profile physical/spectral L² identity for the literal
normalized radial polynomial profile. The actual Fourier transform,
physical density and unit axis are unchanged. -/
public theorem manuscript_actual_one_radial_polynomial_profile_parseval
    (d r : ℕ) (q : Fin (r+1) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let b := μ.real (closedBall (0:E) 1)
    let Q := manuscriptBallPolynomialDensity d r q
    let P := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier Q (t • v)
    0 < b →
      (∫ x : E, ‖Q x‖^2 ∂μ) =
        b*((b*((2*Real.pi)^d)⁻¹)*∫ ξ : E, ‖P ‖ξ‖‖^2 ∂μ) := by
  intro E μ b Q P hb
  obtain ⟨_,hQ₁,hQ₂⟩ := manuscript_ballPolynomial_spectral_domain d r q
  obtain ⟨_,hP⟩ := manuscript_literal_normalized_profile_parseval Q hQ₁ hQ₂ b hb
  have hInt : (∫ ξ : E, ‖Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier Q ξ‖^2 ∂μ) =
      ∫ ξ : E, ‖P ‖ξ‖‖^2 ∂μ := by
    apply integral_congr_ae
    exact ae_of_all μ (fun ξ => congrArg (fun z : ℂ => ‖Complex.ofReal b⁻¹*z‖^2)
      (manuscript_ball_polynomial_literal_Fourier_radial d r q v hv ξ))
  rw [← hInt]
  exact hP

end TuranConvex
