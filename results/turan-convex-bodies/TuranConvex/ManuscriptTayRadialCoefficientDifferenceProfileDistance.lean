module

public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import TuranConvex.ManuscriptActualOneRadialPolynomialProfileParseval
import TuranConvex.ManuscriptCenteredRadialPolynomialDensity
import TuranConvex.ManuscriptRadialPolynomialPhysicalNorm
import TuranConvex.LiteralFourierManuscriptBallPolynomialSpectralDomain
import TuranConvex.LiteralFourierLinearity
import Mathlib.Tactic.Ring

open MeasureTheory Metric Set
open scoped BigOperators

namespace TuranConvex

/-- Literal subtraction of two actual radial ball polynomial
densities, with no reference-profile restriction. -/
public theorem manuscript_tay_ball_polynomial_density_sub
    (d r : ℕ) (q v : Fin (r+1) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    manuscriptBallPolynomialDensity d r (fun j => q j-v j) x =
      manuscriptBallPolynomialDensity d r q x-
        manuscriptBallPolynomialDensity d r v x := by
  let B := closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  have hPoly : manuscriptBallPolynomial (fun j => q j-v j) x =
      manuscriptBallPolynomial q x-manuscriptBallPolynomial v x := by
    simp only [manuscriptBallPolynomial,sub_mul,Finset.sum_sub_distrib]
  change B.indicator _ x=B.indicator _ x-B.indicator _ x
  by_cases hx : x∈B
  · simp only [indicator_of_mem hx,hPoly,Complex.ofReal_sub]
  · simp only [indicator_of_notMem hx,sub_zero]

/-- The actual finite radial coordinate differences are controlled
by the genuine weighted spectral distance of their two profiles.
This uses the existing physical inverse bound and literal
normalized Parseval on their actual difference density. -/
public theorem manuscript_tay_radial_coefficient_difference_le_profile_distance
    (d r : ℕ) (e : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0:E) 1
    let b := μ.real B
    let κ := b*((2*Real.pi)^(d+1))⁻¹
    let P := fun (q : Fin (r+1)→ℝ) (t : ℝ) =>
      Complex.ofReal b⁻¹ * compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) r q) (t • (e:E))
    ∃ C>0, ∀ (q v : Fin (r+1)→ℝ) (j : Fin (r+1)),
      |q j-v j|≤C*Real.sqrt (κ*∫ ξ : E, ‖P q ‖ξ‖-P v ‖ξ‖‖^2 ∂μ) := by
  intro E μ B b κ P
  have he : ‖(e:E)‖=1 := mem_sphere_zero_iff_norm.mp e.property
  have hb : 0<b := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0:E) zero_lt_one).ne'
    (isCompact_closedBall (0:E) 1).measure_lt_top.ne
  have hκ : 0≤κ := mul_nonneg hb.le
    (inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _))
  obtain ⟨C0,hC0,hCoord⟩ := manuscript_radial_polynomial_coordinates_le_physical_L2 d r
  refine ⟨C0*Real.sqrt b,mul_pos hC0 (Real.sqrt_pos.mpr hb),?_⟩
  intro q v j
  let a : Fin (r+1)→ℝ := fun i => q i-v i
  let A : EuclideanSpace ℝ (Fin (r+1)) := WithLp.toLp 2 a
  let Q := manuscriptBallPolynomialDensity (d+1) r q
  let V := manuscriptBallPolynomialDensity (d+1) r v
  let D := manuscriptBallPolynomialDensity (d+1) r a
  have hQ : Integrable Q μ :=
    (manuscript_ballPolynomial_spectral_domain (d+1) r q).2.1
  have hV : Integrable V μ :=
    (manuscript_ballPolynomial_spectral_domain (d+1) r v).2.1
  have hPhys : D=fun x => Q x+(-1:ℂ)*V x := by
    funext x
    change manuscriptBallPolynomialDensity (d+1) r a x=Q x+(-1:ℂ)*V x
    rw [manuscript_tay_ball_polynomial_density_sub,neg_one_mul,sub_eq_add_neg]
  have hF (ξ : E) : compareShapeVariation_manuscriptLiteralFourier D ξ =
      compareShapeVariation_manuscriptLiteralFourier Q ξ-
        compareShapeVariation_manuscriptLiteralFourier V ξ := by
    have H := literalFourier_add_const_mul Q V hQ hV (-1:ℂ) ξ
    rw [← hPhys,neg_one_mul,← sub_eq_add_neg] at H
    exact H
  have hP (t : ℝ) : P a t=P q t-P v t := by
    change Complex.ofReal b⁻¹*compareShapeVariation_manuscriptLiteralFourier D (t • (e:E)) =
      Complex.ofReal b⁻¹*compareShapeVariation_manuscriptLiteralFourier Q (t • (e:E))-
        Complex.ofReal b⁻¹*compareShapeVariation_manuscriptLiteralFourier V (t • (e:E))
    rw [hF,mul_sub]
  have hPar := manuscript_actual_one_radial_polynomial_profile_parseval (d+1) r a (e:E) he hb
  change (∫ x : E,‖D x‖^2 ∂μ)=b*(κ*∫ ξ : E,‖P a ‖ξ‖‖^2 ∂μ) at hPar
  simp_rw [hP] at hPar
  let S := κ*∫ ξ : E,‖P q ‖ξ‖-P v ‖ξ‖‖^2 ∂μ
  have hS : 0≤S := mul_nonneg hκ (integral_nonneg fun _ => sq_nonneg _)
  have hPhysNorm : (∫ x : E,‖D x‖^2 ∂μ)=
      ∫ x in B,(manuscriptRadialPolynomial A x)^2 ∂μ :=
    manuscript_ball_polynomial_density_norm_sq_eq_restricted A
  have hSq : ‖manuscriptRadialPolynomialL2 (d := d) A‖^2=b*S := by
    rw [manuscript_radial_polynomial_L2_norm_sq_eq_physical_integral]
    exact hPhysNorm.symm.trans hPar
  have hNorm : ‖manuscriptRadialPolynomialL2 (d := d) A‖=
      Real.sqrt b*Real.sqrt S := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [hSq,mul_pow,Real.sq_sqrt hb.le,Real.sq_sqrt hS]
  calc
    _ ≤ C0*‖manuscriptRadialPolynomialL2 (d := d) A‖ := hCoord A j
    _ = _ := by rw [hNorm]; change C0*(Real.sqrt b*Real.sqrt S)=(C0*Real.sqrt b)*Real.sqrt S; ring

end TuranConvex
