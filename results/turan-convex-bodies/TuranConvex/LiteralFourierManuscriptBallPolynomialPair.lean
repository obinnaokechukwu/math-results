module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TuranConvex.LiteralFourierManuscriptNormalizedCross
import TuranConvex.LiteralFourierManuscriptBallPolynomialPhysicalEndpoint
import TuranConvex.LiteralFourierManuscriptBallPolynomialSpectralDomain

open MeasureTheory Set Metric
open scoped ComplexConjugate

namespace TuranConvex

/-- Finite profile pairing for an actual supplied radial ball lift U.
The statement does not assert existence of the lift for a line factor. -/
public theorem manuscript_ballPolynomial_finite_spectral_pair
    (d r : ℕ) (hd : 0 < d) (q : Fin (r+1) → ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℂ)
    (hU : Integrable U) (hU₂ : MemLp U 2 volume)
    (hS : tsupport U ⊆ closedBall 0 1)
    (hRot : ∀ L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (U ∘ L) =ᵐ[volume] U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let B := closedBall (0 : E) 1
    let b := μ.real B
    let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
    let c := fun j : ℕ => ∫ θ : sphere (0 : E) 1, (inner ℝ (v : E) (θ : E))^(2*j) ∂σ
    let F := compareShapeVariation_manuscriptLiteralFourier U
    let G := compareShapeVariation_manuscriptLiteralFourier (manuscriptBallPolynomialDensity d r q)
    (b * ((2 * Real.pi)^d)⁻¹) *
      (∫ ξ, (Complex.ofReal (b⁻¹) * F ξ * conj (Complex.ofReal (b⁻¹) * G ξ)).re) =
      b⁻¹ * ∑ j : Fin (r+1), (q j / c j.val) *
        (∫ x : E, (inner ℝ x (v : E))^(2*j.val) * (U x).re ∂μ) :=
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let B := closedBall (0 : E) 1
  let b := μ.real B
  let Q := manuscriptBallPolynomialDensity d r q
  let D := manuscript_ballPolynomial_spectral_domain d r q
  (@manuscript_literal_normalized_real_cross d U Q hU D.2.1 hU₂ D.2.2 b D.1).trans
    (manuscript_ballPolynomial_physical_endpoint d r hd q U hU hS hRot v)

end TuranConvex
