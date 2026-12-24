module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TuranConvex.ManuscriptActualOneRadialPolynomialProfileIntegrable
import TuranConvex.ManuscriptActualContinuousRadialCoefficientsUniformProfileNorm
import TuranConvex.ManuscriptPolynomialLiteralProfileMeasurable
import TuranConvex.ActualProductSquareIntegrableOfWeightedRows
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Metric
open scoped ENNReal
namespace TuranConvex

/-- Genuine joint angular/frequency square-integrability of a continuous
finite radial polynomial coefficient family on the original Haar sphere. -/
public theorem manuscript_actual_continuous_radial_polynomial_profile_product_square_integrable
    {d : ℕ} (r : ℕ)
    (q : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → Fin (r+1) → ℝ)
    (hq : ∀ j, Continuous (fun θ => q θ j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0:E) 1
    let b := μ.real B
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let S := sphere (0:E) 1
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let P := fun (θ : S) (t : ℝ) => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) r (q θ)) (t • (e:E))
    let Z := fun p : S×E => P p.1 ‖p.2‖
    Measurable Z ∧ Integrable (fun p => ‖Z p‖^2) (σ.prod μ) := by
  intro E μ B b ν σ S e P Z
  let κ := b*((2*Real.pi)^(d+1))⁻¹
  have hb : 0 < b := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0:E) zero_lt_one).ne'
    (isCompact_closedBall (0:E) 1).measure_lt_top.ne
  have hκ : 0 < κ := mul_pos hb (inv_pos.mpr (pow_pos (mul_pos zero_lt_two Real.pi_pos) _))
  have hν0 : ν univ ≠ 0 := by
    rw [ne_eq,Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  have : IsProbabilityMeasure σ := ⟨by
    change ((ν univ)⁻¹ • ν) univ = 1
    rw [smul_apply,smul_eq_mul,mul_comm,ENNReal.mul_inv_cancel hν0 (measure_ne_top ν univ)]⟩
  have he : ‖(e:E)‖ = 1 := mem_sphere_zero_iff_norm.mp e.property
  have hRows (θ : S) : Integrable (fun ξ:E => ‖Z (θ,ξ)‖^2) μ :=
    manuscript_actual_one_radial_polynomial_profile_integrable (d+1) r (q θ) (e:E) he hb
  have hZM : Measurable Z :=
    manuscript_polynomial_literal_profile_joint_measurable d r (e:E) b⁻¹ q
      (fun j => (hq j).measurable)
  obtain ⟨C,hC,hNorm⟩ := manuscript_actual_continuous_radial_coefficients_uniform_profile_norm r q hq
  let A (θ:S) : ℝ := ∫ ξ:E, ‖Z (θ,ξ)‖^2 ∂μ
  have hAM : Measurable A :=
    (hZM.norm.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'.measurable
  have hAn (θ:S) : 0 ≤ A θ := integral_nonneg fun _ => sq_nonneg _
  have hAb (θ:S) : A θ ≤ C^2/κ := by
    have hN : Real.sqrt (κ*A θ) ≤ C := hNorm θ
    have hS := (sq_le_sq₀ (Real.sqrt_nonneg _) hC).mpr hN
    rw [Real.sq_sqrt (mul_nonneg hκ.le (hAn θ))] at hS
    exact (le_div_iff₀ hκ).mpr (by rw [mul_comm]; exact hS)
  have hAI : Integrable A σ := Integrable.of_bound hAM.aestronglyMeasurable (C^2/κ)
    (ae_of_all _ fun θ => by rw [Real.norm_of_nonneg (hAn θ)]; exact hAb θ)
  refine ⟨hZM,?_⟩
  exact actual_product_square_integrable_of_weighted_rows σ μ (fun _ => 1)
    measurable_const (fun _ => one_ne_zero) Z hZM.aestronglyMeasurable
    (ae_of_all _ hRows) hAI

end TuranConvex
