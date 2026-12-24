module
public import TuranConvex.ManuscriptActualContinuousRadialCoefficientsUniformProfileNorm
public import TuranConvex.ManuscriptLiteralRadialProfileUnitAddScaled
import TuranConvex.ManuscriptAffineProfileNormUpper

open MeasureTheory Set Metric
open scoped ENNReal
namespace TuranConvex

/-- Exact affine first-coefficient angular families give the literal
comparison center distance τ(s)=O(|s|). The bound follows from the
actual H norm of the normalized Fourier polynomial and not a formal
coordinate norm. All affine coefficients are measurable. -/
public theorem manuscript_actual_affine_radial_profile_tau_bound
    {d : ℕ} (r : ℕ)
    (q : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → Fin (r+1) → ℝ)
    (hq : ∀ j, Continuous (fun θ => q θ j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0:E) 1
    let b := μ.real B
    let S := sphere (0:E) 1
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let κ := b*((2*Real.pi)^(d+1))⁻¹
    let a := fun (s : ℝ) (θ : S) (j : Fin (r+1)) => (if j = 0 then 1 else 0)+s*q θ j
    let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier (B.indicator (fun _ => (1:ℂ))) (t • (e:E))
    let P := fun (s : ℝ) (θ : S) (t : ℝ) => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) r (a s θ)) (t • (e:E))
    ∃ C ≥ 0, ∀ s : ℝ,
      (∀ j, Measurable (fun θ => a s θ j)) ∧
      ∀ θ, Real.sqrt (κ*∫ ξ : E, ‖P s θ ‖ξ‖-Φ ‖ξ‖‖^2 ∂μ) ≤ C* |s| := by
  intro E μ B b S e κ a Φ P
  let R (θ : S) (t : ℝ) := Complex.ofReal b⁻¹ *
    compareShapeVariation_manuscriptLiteralFourier
      (manuscriptBallPolynomialDensity (d+1) r (q θ)) (t • (e:E))
  obtain ⟨C,hC,hR⟩ := manuscript_actual_continuous_radial_coefficients_uniform_profile_norm r q hq
  refine ⟨C,hC,fun s => ⟨?_,?_⟩⟩
  · intro j
    exact measurable_const.add (measurable_const.mul (hq j).measurable)
  · intro θ
    have hAffine (t : ℝ) : P s θ t = Φ t+(s:ℂ)*R θ t :=
      manuscript_literal_radial_profile_unit_add_scaled (d+1) r (q θ) s (e:E) t
    exact manuscript_affine_profile_norm_upper μ
      (fun ξ : E => P s θ ‖ξ‖) (fun ξ : E => Φ ‖ξ‖)
      (fun ξ : E => R θ ‖ξ‖) s κ C (fun ξ => hAffine ‖ξ‖) (hR θ)

end TuranConvex
