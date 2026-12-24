module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualEtaProfileEnergyIntegrable

open MeasureTheory Metric Set
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_actual_eta_real_sqrt_sq_control
    {d : ℕ} (r : ℕ) (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hKB : closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) (1/2) ⊆ K)
    (hKt : K ⊆ closedBall 0 2)
    (q : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 → Fin (r+1) → ℝ)
    (hq : ∀ j, Measurable (fun θ => q θ j)) (τ : ℝ) (hτ : 0 ≤ τ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let b := μ.real (closedBall (0 : E) 1)
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let S := sphere (0 : E) 1
    let e₀ : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let h := fun θ : S => sSup ((fun y => inner ℝ (θ : E) y) '' K)
    let ω := σ.withDensity (fun θ => (Real.toNNReal (((h θ)^(d+1))⁻¹) : ℝ≥0∞))
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ)))
    let φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        ((closedBall (0 : E) 1).indicator (fun _ => (1 : ℂ))) (t • (e₀ : E))
    let P := fun (θ : S) (t : ℝ) => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) r (q θ)) (t • (e₀ : E))
    let ψ := fun (θ : S) (t : ℝ) => Θ ((t/h θ) • (θ : E))
    let κ := b*((2*Real.pi)^(d+1))⁻¹
    let z := fun θ : S => Real.sqrt (κ*∫ ξ : E, ((ψ θ ‖ξ‖).re-(P θ ‖ξ‖).re)^2 ∂μ)
    let A := fun θ : S => κ*∫ ξ : E, ‖P θ ‖ξ‖ - ψ θ ‖ξ‖‖^2 ∂μ
    (∀ θ, Real.sqrt (κ * ∫ ξ : E, ‖P θ ‖ξ‖-φ ‖ξ‖‖^2 ∂μ) ≤ τ) →
    Integrable (fun θ => (z θ)^2) ω ∧
      (∫ θ, (z θ)^2 ∂ω) ≤ ∫ θ, A θ ∂ω := by
  intro E μ b ν σ S e₀ h ω Θ φ P ψ κ z A hNorm
  obtain ⟨hAK,ha,hRows⟩ := manuscript_actual_eta_profile_energy_integrable
    r K hK hKB hKt q hq τ hτ hNorm
  let a := fun θ : S => κ*∫ ξ : E, ((P θ ‖ξ‖-ψ θ ‖ξ‖).re)^2 ∂μ
  have hκ : 0 ≤ κ := mul_nonneg ENNReal.toReal_nonneg
    (inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _))
  have hza (θ : S) : (z θ)^2 = a θ := by
    have H : 0 ≤ κ*∫ ξ : E, ((ψ θ ‖ξ‖).re-(P θ ‖ξ‖).re)^2 ∂μ :=
      mul_nonneg hκ (integral_nonneg fun _ => sq_nonneg _)
    apply (Real.sq_sqrt H).trans
    apply congrArg (fun x : ℝ => κ*x)
    apply integral_congr_ae
    exact ae_of_all μ fun ξ => by
      change ((ψ θ ‖ξ‖).re-(P θ ‖ξ‖).re)^2 = ((P θ ‖ξ‖-ψ θ ‖ξ‖).re)^2
      rw [Complex.sub_re]
      rw [← neg_sub ((P θ ‖ξ‖).re) ((ψ θ ‖ξ‖).re),neg_sq]
  have hIa : Integrable a ω := ha
  have hIA : Integrable A ω := hAK
  have hz : Integrable (fun θ => (z θ)^2) ω :=
    hIa.congr (ae_of_all _ fun θ => (hza θ).symm)
  refine ⟨hz,integral_mono_ae hz hIA ?_⟩
  filter_upwards [hRows] with θ hθ
  rw [hza θ]
  apply mul_le_mul_of_nonneg_left _ hκ
  apply integral_mono_of_nonneg (ae_of_all μ (fun _ => sq_nonneg _)) hθ
  exact ae_of_all μ fun ξ => by
    let w := P θ ‖ξ‖-ψ θ ‖ξ‖
    have H : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    change (w.re)^2 ≤ ‖w‖^2
    exact sq_le_sq.mpr (by simpa only [abs_norm] using H)

end TuranConvex
