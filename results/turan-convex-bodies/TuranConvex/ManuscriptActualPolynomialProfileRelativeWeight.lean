module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TuranConvex.ManuscriptActualEtaProfileEnergyIntegrable
import TuranConvex.ManuscriptActualIndicatorProfileEnergiesForDefect
import TuranConvex.ManuscriptPolynomialLiteralProfileMeasurable
import TuranConvex.ManuscriptActualRelativeWeightEnergyTransfer
import Mathlib.Tactic.Positivity

open MeasureTheory Set Metric
open scoped ENNReal
namespace TuranConvex

/-- Actual polynomial-vs-indicator profile energy in both Haar sphere
measures. The same literal A occurring in the comparison is measured
with σ and ω; no measurability/integrability of that residual is supplied. -/
public theorem manuscript_actual_polynomial_profile_relative_weight
    {d : ℕ} (r : ℕ) (X : Set (EuclideanSpace ℝ (Fin (d+1)))) (hX : IsCompact X)
    (hHalf : closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) (1/2) ⊆ X)
    (hTop : X ⊆ closedBall 0 2)
    (q : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 → Fin (r+1) → ℝ)
    (hq : ∀ j, Measurable (fun θ => q θ j)) (τ : ℝ) (hτ : 0 ≤ τ)
    (c : ℝ) (hc : c ≤ 1/2) :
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
    Continuous h → (∀ θ, 0 < h θ) →
    (∀ θ, |((h θ)^(d+1))⁻¹-1| ≤ c) →
    (∀ θ, Real.sqrt (κ * ∫ ξ : E, ‖P θ ‖ξ‖ - Φ ‖ξ‖‖^2 ∂μ) ≤ τ) →
      Integrable A ω ∧ Integrable A σ ∧ (∀ θ, 0 ≤ A θ) ∧
      |(∫ θ, A θ ∂ω)-(∫ θ, A θ ∂σ)| ≤ c*(∫ θ, A θ ∂σ) := by
  intro E μ B b σ S e h ω Θ ψ Φ P κ A hH hp hclose hNorm
  obtain ⟨hA,_,_⟩ := manuscript_actual_eta_profile_energy_integrable r X hX hHalf hTop q hq τ hτ hNorm
  obtain ⟨_,_,_,hψM,_,_,_⟩ :=
    manuscript_actual_indicator_profile_energies_for_defect X hX hHalf hTop
  have hPM : Measurable (fun p : S × E => P p.1 ‖p.2‖) :=
    manuscript_polynomial_literal_profile_joint_measurable d r (e:E) b⁻¹ q hq
  let Z := fun p : S × E => P p.1 ‖p.2‖ - ψ p.1 ‖p.2‖
  have hZM : Measurable Z := hPM.sub hψM
  have hAM : Measurable A :=
    measurable_const.mul (hZM.norm.pow_const (2 : ℕ)).stronglyMeasurable.integral_prod_right'.measurable
  have hκ : 0 ≤ κ := mul_nonneg ENNReal.toReal_nonneg
    (inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _))
  have hAn (θ : S) : 0 ≤ A θ := mul_nonneg hκ (integral_nonneg fun _ => sq_nonneg _)
  have hωEq : ω = σ.withDensity (fun θ : S => ENNReal.ofReal (((h θ)^(d+1))⁻¹)) := by
    rfl
  have hA' : Integrable A (σ.withDensity (fun θ : S => ENNReal.ofReal (((h θ)^(d+1))⁻¹))) :=
    hωEq ▸ hA
  obtain ⟨hAI,_,hErr⟩ := manuscript_actual_relative_weight_energy_transfer h A hH hp hAM hAn c hc hclose hA'
  refine ⟨hA,hAI,hAn,?_⟩
  rw [hωEq]
  exact hErr

end TuranConvex
