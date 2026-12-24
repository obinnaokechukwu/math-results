module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualEtaProfileEnergyIntegrable
import TuranConvex.ManuscriptActualComparisonSupportBounds
import TuranConvex.ManuscriptActualComparisonSphereWeightMassBound
import Mathlib.Tactic.Positivity

open MeasureTheory Set Metric
open scoped ENNReal
namespace TuranConvex

/-- Convert the pointwise strong-H Taylor remainder on the actual
reference spectral profiles into the genuine weighted angular
η of the comparison lemma, with only a dimensional factor. This
pays the measure-integration step independently of the Taylor proof. -/
public theorem manuscript_actual_uniform_profile_remainder_weighted_eta
    {d : ℕ} (r : ℕ) (X : Set (EuclideanSpace ℝ (Fin (d+1)))) (hX : IsCompact X)
    (hHalf : closedBall (0:EuclideanSpace ℝ (Fin (d+1))) (1/2) ⊆ X)
    (hTop : X ⊆ closedBall 0 2)
    (q : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → Fin (r+1) → ℝ)
    (hq : ∀ j, Measurable (fun θ => q θ j)) (τ Berr : ℝ)
    (hτ : 0 ≤ τ) (hBerr : 0 ≤ Berr) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0:E) 1
    let b := μ.real B
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let S := sphere (0:E) 1
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let h := fun θ : S => sSup ((fun z => inner ℝ (θ:E) z) '' X)
    let ω := σ.withDensity (fun θ => ↑(Real.toNNReal (((h θ)^(d+1))⁻¹)))
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (X.indicator (fun _ : E => (↑((μ.real X)⁻¹) : ℂ)))
    let ψ := fun (θ : S) (t : ℝ) => Θ ((t/h θ) • (θ:E))
    let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier (B.indicator (fun _ => (1 : ℂ))) (t • (e:E))
    let P := fun (θ : S) (t : ℝ) => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) r (q θ)) (t • (e:E))
    let κ := b*((2*Real.pi)^(d+1))⁻¹
    let A := fun θ => κ * ∫ ξ : E, ‖P θ ‖ξ‖ - ψ θ ‖ξ‖‖^2 ∂μ
    (∀ θ, Real.sqrt (κ*∫ ξ : E, ‖P θ ‖ξ‖ - Φ ‖ξ‖‖^2 ∂μ) ≤ τ) →
    (∀ θ, Real.sqrt (A θ) ≤ Berr) →
    Integrable A ω ∧ Real.sqrt (∫ θ, A θ ∂ω) ≤ Real.sqrt ((2:ℝ)^(d+1))*Berr := by
  intro E μ B b σ S e h ω Θ ψ Φ P κ A hNorm hRemainder
  obtain ⟨hAI,_,_⟩ := manuscript_actual_eta_profile_energy_integrable
    r X hX hHalf hTop q hq τ hτ hNorm
  have hLower (θ : S) : (1:ℝ)/2 ≤ h θ :=
    (manuscript_actual_comparison_support_bounds X hX hHalf hTop).2 θ |>.1
  obtain ⟨hfin,hMass⟩ := manuscript_actual_comparison_sphere_weight_mass_bound d h hLower
  have : IsFiniteMeasure ω := ⟨hfin⟩
  have hκ : 0 ≤ κ := mul_nonneg ENNReal.toReal_nonneg
    (inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _))
  have hAn (θ : S) : 0 ≤ A θ := mul_nonneg hκ (integral_nonneg fun _ => sq_nonneg _)
  have hUpper (θ : S) : A θ ≤ Berr^2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hRemainder θ) 2
    rw [Real.sq_sqrt (hAn θ)] at hsq
    exact hsq
  have hInt := integral_mono_ae hAI (integrable_const (Berr^2))
    (ae_of_all ω hUpper)
  rw [integral_const,smul_eq_mul] at hInt
  have hInt' : (∫ θ, A θ ∂ω) ≤ (2:ℝ)^(d+1)*Berr^2 :=
    hInt.trans (mul_le_mul_of_nonneg_right hMass (sq_nonneg _))
  refine ⟨hAI,(Real.sqrt_le_sqrt hInt').trans_eq ?_⟩
  rw [Real.sqrt_mul (pow_nonneg zero_le_two _),Real.sqrt_sq hBerr]

end TuranConvex
