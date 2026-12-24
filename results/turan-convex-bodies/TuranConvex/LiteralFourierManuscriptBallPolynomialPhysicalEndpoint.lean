module
public import TuranConvex.LiteralFourierManuscriptBallPolynomialPhysical

open MeasureTheory Set Metric
open scoped ComplexConjugate

namespace TuranConvex

/-- Finite profile pairing for an actual supplied radial ball lift U.
The statement does not assert existence of the lift for a line factor. -/
public theorem manuscript_ballPolynomial_physical_endpoint
    (d r : ℕ) (hd : 0 < d) (q : Fin (r+1) → ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℂ)
    (hU : Integrable U)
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
    b⁻¹ * (∫ x, (U x * conj (manuscriptBallPolynomialDensity d r q x)).re) =
      b⁻¹ * ∑ j : Fin (r+1), (q j / c j.val) *
        (∫ x : E, (inner ℝ x (v : E))^(2*j.val) * (U x).re ∂μ) :=
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let B := closedBall (0 : E) 1
  let b := μ.real B
  congrArg (fun a : ℝ => b⁻¹ * a)
    (manuscript_ballPolynomial_pairing_physical d r hd q U hU hS hRot v)

end TuranConvex
