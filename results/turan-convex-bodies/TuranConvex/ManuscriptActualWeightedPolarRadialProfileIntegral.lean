module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.LiteralFourierManuscriptNormalizedPolar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace TuranConvex

public theorem manuscript_actual_weighted_polar_radial_profile_integral
    {d : ℕ} (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ) (hf : Integrable f)
    (h : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 → ℝ)
    (hC : Continuous h) (hh : ∀ θ, 0 < h θ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let w := fun θ => Real.toNNReal (((h θ)^(d+1))⁻¹)
    let omegaK := σ.withDensity (fun θ => (w θ : ℝ≥0∞))
    let L := fun θ : sphere (0 : E) 1 => ∫ x : E, f ((‖x‖ / h θ) • (θ : E)) ∂μ
    Integrable L omegaK ∧ (∫ θ, L θ ∂omegaK) = ∫ x, f x ∂μ := by
  intro E μ ν σ w omegaK L
  let T := sphere (0 : E) 1
  let b := μ.real (closedBall (0 : E) 1)
  let ρ := Measure.volumeIoiPow d
  let A := fun θ : T => ∫ r : Ioi (0 : ℝ), f ((r : ℝ) • (θ : E)) ∂ρ
  let J := fun θ : T =>
    ∫ t in Ioi (0 : ℝ), t^d • f (((h θ)⁻¹ * t) • (θ : E))
  let S := fun θ : T => ((h θ)^(d+1))⁻¹ • J θ
  have hD : Module.finrank ℝ E = d+1 := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d+1)
  have hD' : Module.finrank ℝ E - 1 = d :=
    (congrArg (fun n : ℕ => n-1) hD).trans (Nat.add_sub_cancel d 1)
  have hPolar := manuscript_physical_polar_integral μ f hf
  simp only [hD'] at hPolar
  have hAI : Integrable A ν := hPolar.1.integral_prod_left
  have hAeq (θ : T) : A θ = S θ := by
    have hwM : Measurable (fun r : Ioi (0 : ℝ) => Real.toNNReal ((r : ℝ)^d)) :=
      (measurable_subtypeVal.pow_const d).real_toNNReal
    calc
      _ = ∫ r in Ioi (0 : ℝ), r^d • f (r • (θ : E)) := by
        simp only [A,ρ,Measure.volumeIoiPow,ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul hwM,
          integral_subtype_comap measurableSet_Ioi
            (fun r => Real.toNNReal (r^d) • f (r • (θ : E)))]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        change Real.toNNReal (r^d) • f (r • (θ : E)) = r^d • f (r • (θ : E))
        rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hr.out.le _)]
      _ = _ := manuscript_positive_ray_support_rescale d (h θ) (hh θ) (fun r : ℝ => f (r • (θ : E)))
  have hSI : Integrable S σ :=
    (hAI.congr (ae_of_all ν hAeq)).smul_measure (ENNReal.inv_ne_top.mpr
      (show ν univ ≠ 0 from by rw [ne_eq,Measure.measure_univ_eq_zero]; exact μ.toSphere_ne_zero))
  have hL (θ : T) : L θ = (((d+1 : ℕ) : ℝ)*b) • J θ := by
    have H := integral_fun_norm_addHaar μ (fun t : ℝ => f ((t / h θ) • (θ : E)))
    rw [hD',hD,← μ.addHaar_real_closedBall_eq_addHaar_real_ball] at H
    have hRay (t : ℝ) : t / h θ = (h θ)⁻¹ * t := by rw [div_eq_mul_inv,mul_comm]
    simpa only [L,J,b,hRay,← Nat.cast_smul_eq_nsmul ℝ,← mul_smul] using H
  have hwM : Measurable w :=
    (continuous_real_toNNReal.comp ((hC.pow (d+1)).inv₀
      (fun θ => pow_ne_zero _ (hh θ).ne'))).measurable
  have hEval (θ : T) : w θ • L θ = (((d+1 : ℕ) : ℝ)*b) • S θ := by
    rw [hL θ,NNReal.smul_def]
    change (Real.toNNReal (((h θ)^(d+1))⁻¹) : ℝ) •
      ((((d+1 : ℕ) : ℝ)*b) • J θ) = (((d+1 : ℕ) : ℝ)*b) •
        (((h θ)^(d+1))⁻¹ • J θ)
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr (pow_nonneg (hh θ).le _)),smul_comm]
  constructor
  · exact (integrable_withDensity_iff_integrable_smul hwM).mpr
      ((hSI.smul (((d+1 : ℕ) : ℝ)*b)).congr (ae_of_all σ (fun θ => (hEval θ).symm)))
  · change (∫ θ, L θ ∂(σ.withDensity (fun θ => (w θ : ℝ≥0∞)))) = ∫ x, f x ∂μ
    rw [integral_withDensity_eq_integral_smul hwM]
    calc
      _ = ∫ θ, (((d+1 : ℕ) : ℝ)*b) • S θ ∂σ :=
        integral_congr_ae (ae_of_all σ hEval)
      _ = (((d+1 : ℕ) : ℝ)*b) • ∫ θ, S θ ∂σ := integral_smul _ _
      _ = _ := by
        have H := manuscript_normalized_support_polar_integral μ f hf h hh
        change (∫ x, f x ∂μ) = ((Module.finrank ℝ E : ℝ)*b) •
          ∫ θ : T, ((h θ)^(Module.finrank ℝ E))⁻¹ •
            (∫ t in Ioi (0 : ℝ), t^(Module.finrank ℝ E-1) •
              f (((h θ)⁻¹*t) • (θ : E))) ∂σ at H
        rw [hD',hD] at H
        exact H.symm

end TuranConvex
