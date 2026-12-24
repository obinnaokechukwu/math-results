module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Real.Sqrt
import TuranConvex.ManuscriptCenteredRadialPolynomialDensity
import TuranConvex.ManuscriptRadialPolynomialPhysicalNorm
import TuranConvex.ManuscriptLiteralNormalizedProfileParseval
import TuranConvex.LiteralFourierManuscriptBallPolynomialSpectralDomain
import TuranConvex.ManuscriptBallPolynomialLiteralFourierRadial
import TuranConvex.LiteralFourierLinearity
import Mathlib.Tactic.Ring

open MeasureTheory Metric Set
open scoped BigOperators

namespace TuranConvex

/-- The finite coefficients in the manuscript's pairing formula, after subtracting
the unit-ball profile φ, controlled by the exact normalized spectral norm of
the same literal profile difference. The reference axis is fixed for all directions. -/
public theorem manuscript_centered_radial_coefficients_le_literal_profile_norm
    (d r : ℕ) (e : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let B := closedBall (0 : E) 1
    let μ : Measure E := volume
    let b := μ.real B
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let c := fun j : Fin (r+1) =>
      ∫ y : sphere (0 : E) 1, (inner ℝ (e : E) (y : E))^(2*j.val) ∂σ
    let φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier (B.indicator (fun _ => (1 : ℂ)))
        (t • (e : E))
    ∃ C : ℝ, 0 < C ∧ ∀ q : Fin (r+1) → ℝ,
      let P := fun t : ℝ => Complex.ofReal b⁻¹ *
        compareShapeVariation_manuscriptLiteralFourier (manuscriptBallPolynomialDensity (d+1) r q)
          (t • (e : E))
      Integrable (fun x : E => ‖P ‖x‖ - φ ‖x‖‖^2) μ ∧
        (∑ j : Fin (r+1), |(q j - if j = 0 then 1 else 0) / c j|) ≤
          C * Real.sqrt ((b * ((2 * Real.pi)^(d+1))⁻¹) *
            ∫ x : E, ‖P ‖x‖ - φ ‖x‖‖^2 ∂μ) := by
  intro E B μ b σ c φ
  have he : ‖(e : E)‖ = 1 := by
    simpa only [mem_sphere,dist_zero_right] using e.property
  have hbTop : μ B < ⊤ := (isCompact_closedBall (0 : E) 1).measure_lt_top
  have hb : 0 < b := ENNReal.toReal_pos (measure_closedBall_pos μ (0 : E) zero_lt_one).ne' hbTop.ne
  let κ := ((2 * Real.pi)^(d+1))⁻¹
  have hκ : 0 ≤ κ := inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _)
  obtain ⟨C0,hC0,hCoord⟩ := manuscript_radial_polynomial_coordinates_le_physical_L2 d r
  let W : ℝ := ∑ j : Fin (r+1), |(c j)⁻¹|
  have hW : 0 ≤ W := Finset.sum_nonneg fun j _ => abs_nonneg ((c j)⁻¹)
  let C := (C0 * Real.sqrt b) * (W+1)
  refine ⟨C, mul_pos (mul_pos hC0 (Real.sqrt_pos.2 hb)) (add_pos_of_nonneg_of_pos hW zero_lt_one), ?_⟩
  intro q P
  let qΔ := manuscriptProfileDeltaCoefficients q
  let a : EuclideanSpace ℝ (Fin (r+1)) := WithLp.toLp 2 qΔ
  let Q := manuscriptBallPolynomialDensity (d+1) r q
  let QΔ := manuscriptBallPolynomialDensity (d+1) r qΔ
  let Q0 := B.indicator (fun _ => (1 : ℂ))
  have hQ : Integrable Q μ := (manuscript_ballPolynomial_spectral_domain (d+1) r q).2.1
  have hD := manuscript_ballPolynomial_spectral_domain (d+1) r qΔ
  have hQ0 : Integrable Q0 μ :=
    (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const hbTop.ne)
  have hPhysical : QΔ = fun x => Q x + (-1 : ℂ) * Q0 x := by
    funext x
    change manuscriptBallPolynomialDensity (d+1) r qΔ x = Q x + (-1 : ℂ) * Q0 x
    rw [manuscript_ball_polynomial_density_sub_unit_ball, neg_one_mul, sub_eq_add_neg]
  have hFourier (ξ : E) :
      compareShapeVariation_manuscriptLiteralFourier QΔ ξ =
        compareShapeVariation_manuscriptLiteralFourier Q ξ -
        compareShapeVariation_manuscriptLiteralFourier Q0 ξ := by
    have H := literalFourier_add_const_mul Q Q0 hQ hQ0 (-1 : ℂ) ξ
    rw [← hPhysical, neg_one_mul, ← sub_eq_add_neg] at H
    exact H
  have hSpec : (fun ξ : E =>
      ‖Complex.ofReal b⁻¹ * compareShapeVariation_manuscriptLiteralFourier QΔ ξ‖^2) =
      fun ξ : E => ‖P ‖ξ‖ - φ ‖ξ‖‖^2 := by
    funext ξ
    change ‖Complex.ofReal b⁻¹ * compareShapeVariation_manuscriptLiteralFourier
      (manuscriptBallPolynomialDensity (d+1) r qΔ) ξ‖^2 = _
    rw [manuscript_ball_polynomial_literal_Fourier_radial (d+1) r qΔ (e : E) he ξ]
    change ‖Complex.ofReal b⁻¹ * compareShapeVariation_manuscriptLiteralFourier QΔ
       (‖ξ‖ • (e : E))‖^2 =
      ‖Complex.ofReal b⁻¹ * compareShapeVariation_manuscriptLiteralFourier Q
        (‖ξ‖ • (e : E)) - Complex.ofReal b⁻¹ * compareShapeVariation_manuscriptLiteralFourier Q0
        (‖ξ‖ • (e : E))‖^2
    rw [hFourier, mul_sub]
  obtain ⟨hInt,hPar⟩ := manuscript_literal_normalized_profile_parseval QΔ hD.2.1 hD.2.2 b hb
  change Integrable (fun ξ : E =>
    ‖Complex.ofReal b⁻¹ * compareShapeVariation_manuscriptLiteralFourier QΔ ξ‖^2) μ at hInt
  change (∫ x, ‖QΔ x‖^2 ∂μ) = b * ((b * κ) * ∫ ξ : E,
    ‖Complex.ofReal b⁻¹ * compareShapeVariation_manuscriptLiteralFourier QΔ ξ‖^2 ∂μ) at hPar
  rw [hSpec] at hInt hPar
  refine ⟨hInt,?_⟩
  let S := (b * κ) * ∫ ξ : E, ‖P ‖ξ‖ - φ ‖ξ‖‖^2 ∂μ
  have hS : 0 ≤ S := mul_nonneg (mul_nonneg hb.le hκ)
    (integral_nonneg fun ξ => sq_nonneg ‖P ‖ξ‖ - φ ‖ξ‖‖)
  have hPhysIntegral : (∫ x, ‖QΔ x‖^2 ∂μ) =
      ∫ x in B, (manuscriptRadialPolynomial a x)^2 ∂μ :=
    manuscript_ball_polynomial_density_norm_sq_eq_restricted a
  have hSq : ‖manuscriptRadialPolynomialL2 (d := d) a‖^2 = b * S := by
    rw [manuscript_radial_polynomial_L2_norm_sq_eq_physical_integral]
    exact hPhysIntegral.symm.trans hPar
  have hNorm : ‖manuscriptRadialPolynomialL2 (d := d) a‖ = Real.sqrt b * Real.sqrt S := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [hSq, mul_pow, Real.sq_sqrt hb.le, Real.sq_sqrt hS]
  change (∑ j, |qΔ j / c j|) ≤ C * Real.sqrt S
  calc
    _ ≤ ∑ j : Fin (r+1), (C0 * ‖manuscriptRadialPolynomialL2 (d := d) a‖) * |(c j)⁻¹| := by
      apply Finset.sum_le_sum
      intro j _
      rw [div_eq_mul_inv, abs_mul]
      exact mul_le_mul_of_nonneg_right (hCoord a j) (abs_nonneg _)
    _ = (C0 * ‖manuscriptRadialPolynomialL2 (d := d) a‖) * W := (Finset.mul_sum _ _ _).symm
    _ ≤ (C0 * ‖manuscriptRadialPolynomialL2 (d := d) a‖) * (W+1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (mul_nonneg hC0.le (norm_nonneg _))
    _ = _ := by
      rw [hNorm]
      change C0 * (Real.sqrt b * Real.sqrt S) * (W+1) =
        ((C0 * Real.sqrt b) * (W+1)) * Real.sqrt S
      ring

end TuranConvex
