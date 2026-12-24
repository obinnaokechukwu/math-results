module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
import TuranConvex.ManuscriptActualBallPolynomialDensityL2Upper
import TuranConvex.ManuscriptActualOneRadialPolynomialProfileParseval
import TuranConvex.ManuscriptScaledSquareRootUpper

open MeasureTheory Set Metric
open scoped BigOperators
namespace TuranConvex

/-- One actual coefficient vector has its literal normalized radial
Fourier H norm bounded by the coefficient ℓ¹ norm upper bound. -/
public theorem manuscript_actual_one_radial_polynomial_profile_upper
    (d r : ℕ) (q : Fin (r+1) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1)
    (C : ℝ) (hC : 0 ≤ C) (hSum : ∑ j, |q j| ≤ C) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let b := μ.real (closedBall (0:E) 1)
    let Q := manuscriptBallPolynomialDensity d r q
    let P := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier Q (t • v)
    0 < b →
      Real.sqrt ((b*((2*Real.pi)^d)⁻¹)*∫ ξ : E, ‖P ‖ξ‖‖^2 ∂μ) ≤ C := by
  intro E μ b Q P hb
  have hBound : (∫ x : E, ‖Q x‖^2 ∂μ) ≤ b*C^2 :=
    manuscript_actual_ball_polynomial_density_L2_upper d r q C hSum
  have hEq : (∫ x : E, ‖Q x‖^2 ∂μ) =
      b*((b*((2*Real.pi)^d)⁻¹)*∫ ξ : E, ‖P ‖ξ‖‖^2 ∂μ) :=
    manuscript_actual_one_radial_polynomial_profile_parseval d r q v hv hb
  exact manuscript_scaled_square_root_upper b _ _ C hb hC hEq hBound

end TuranConvex
