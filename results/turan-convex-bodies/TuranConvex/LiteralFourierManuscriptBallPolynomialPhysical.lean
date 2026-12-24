module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationActualBallPolyPhysicalPairingFiniteDirectionalMoments

open MeasureTheory Set Metric
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_ballPolynomial_pairing_physical
    (d r : ℕ) (hd : 0 < d) (q : Fin (r+1) → ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℂ)
    (hU : Integrable U) (hS : tsupport U ⊆ closedBall 0 1)
    (hRot : ∀ L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (U ∘ L) =ᵐ[volume] U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
    let c := fun j : ℕ => ∫ θ : sphere (0 : E) 1, (inner ℝ (v : E) (θ : E))^(2*j) ∂σ
    (∫ x, (U x * conj (manuscriptBallPolynomialDensity d r q x)).re) =
      ∑ j : Fin (r+1), (q j / c j.val) *
        (∫ x : E, (inner ℝ x (v : E))^(2*j.val) * (U x).re ∂μ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let B := closedBall (0 : E) 1
  let Q := manuscriptBallPolynomialDensity d r q
  let P := manuscriptBallPolynomial (d := d) q
  have hem : (∫ x, (U x * conj (Q x)).re) = ∫ x, P x * (U x).re := by
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change (U x * conj (Q x)).re = P x * (U x).re
    by_cases hx : x ∈ B
    · rw [show Q x = Complex.ofReal (P x) from indicator_of_mem hx _,
        Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
        mul_zero, sub_zero, mul_comm]
    · have hu : U x = 0 := by
        by_contra hn
        exact hx (hS (subset_tsupport _ (Function.mem_support.mpr hn)))
      rw [hu, zero_mul, Complex.zero_re, mul_zero]
  exact hem.trans
    (compareShapeVariation_actualBallPolyPhysicalPairing_eq_finiteDirectionalMoments d hd r q U hU hS hRot v)

end TuranConvex
