module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
import TuranConvex.ManuscriptPhysicalFourierOrthogonalCovariance
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

open MeasureTheory Metric

namespace TuranConvex

public theorem manuscript_ball_polynomial_literal_Fourier_radial
    (d r : ℕ) (q : Fin (r+1) → ℝ)
    (e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    compareShapeVariation_manuscriptLiteralFourier (manuscriptBallPolynomialDensity d r q) ξ =
    compareShapeVariation_manuscriptLiteralFourier (manuscriptBallPolynomialDensity d r q)
      (‖ξ‖ • e) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Q := manuscriptBallPolynomialDensity d r q
  let x : E := ‖ξ‖ • e
  have hN : ‖x‖ = ‖ξ‖ := by
    change ‖‖ξ‖ • e‖ = ‖ξ‖
    rw [norm_smul,Real.norm_of_nonneg (norm_nonneg ξ),he,mul_one]
  obtain ⟨L,hL⟩ : ∃ L : E ≃ₗᵢ[ℝ] E, L x = ξ :=
    ⟨_, Submodule.reflection_sub hN⟩
  have hQ (y : E) : Q (L y) = Q y := by
    have hB : L y ∈ closedBall (0 : E) 1 ↔ y ∈ closedBall (0 : E) 1 := by
      simp only [mem_closedBall,dist_zero_right,L.norm_map]
    change manuscriptBallPolynomialDensity d r q (L y) =
      manuscriptBallPolynomialDensity d r q y
    unfold manuscriptBallPolynomialDensity
    by_cases hy : y ∈ closedBall (0 : E) 1
    · rw [Set.indicator_of_mem (hB.mpr hy),Set.indicator_of_mem hy]
      simp only [manuscriptBallPolynomial,L.norm_map]
    · rw [Set.indicator_of_notMem (mt hB.mp hy),Set.indicator_of_notMem hy]
  have H := manuscript_physical_fourier_integral_orthogonal_covariance L Q x (-1)
  rw [hL] at H
  change compareShapeVariation_manuscriptLiteralFourier Q ξ =
    compareShapeVariation_manuscriptLiteralFourier Q x
  simp only [compareShapeVariation_manuscriptLiteralFourier]
  simp only [neg_one_mul] at H
  refine H.symm.trans ?_
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change Complex.exp ((↑(-inner ℝ y x) : ℂ)*Complex.I)*Q (L y) =
      Complex.exp ((↑(-inner ℝ y x) : ℂ)*Complex.I)*Q y
    rw [hQ y]

end TuranConvex
