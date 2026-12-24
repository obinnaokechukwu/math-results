module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Prod
import TuranConvex.ManuscriptActualIndicatorProfileEnergiesForDefect
import TuranConvex.ManuscriptPolynomialLiteralProfileMeasurable
import TuranConvex.ManuscriptCenteredRadialLiteralProfileNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open MeasureTheory Metric Set
open scoped ENNReal

namespace TuranConvex

/-- The literal η_X energy is integrable for each of K and L. This constructs
angular integrability from joint measurability of the actual polynomial Fourier
family and the original indicator energies, without relying on Bochner zero at
any bad spectral row. The real-part version used in the residual is also paid. -/
public theorem manuscript_actual_eta_profile_energy_integrable
    {d : ℕ} (r : ℕ) (X : Set (EuclideanSpace ℝ (Fin (d+1)))) (hX : IsCompact X)
    (hHalf : closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) (1/2) ⊆ X)
    (hTop : X ⊆ closedBall 0 2)
    (q : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 → Fin (r+1) → ℝ)
    (hq : ∀ j, Measurable (fun θ => q θ j)) (τ : ℝ) (hτ : 0 ≤ τ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0 : E) 1
    let b := μ.real B
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let S := sphere (0 : E) 1
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let h := fun θ : S => sSup ((fun y => inner ℝ (θ : E) y) '' X)
    let ω := σ.withDensity (fun θ => ↑(Real.toNNReal (((h θ)^(d+1))⁻¹)))
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (X.indicator (fun _ : E => (↑((μ.real X)⁻¹) : ℂ)))
    let ψ := fun (θ : S) (t : ℝ) => Θ ((t/h θ) • (θ : E))
    let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier (B.indicator (fun _ => (1 : ℂ))) (t • (e : E))
    let P := fun (θ : S) (t : ℝ) => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) r (q θ)) (t • (e : E))
    let κ := (b * ((2 * Real.pi)^(d+1))⁻¹)
    let A := fun θ => κ * ∫ ξ : E, ‖P θ ‖ξ‖ - ψ θ ‖ξ‖‖^2 ∂μ
    let a := fun θ => κ * ∫ ξ : E, ((P θ ‖ξ‖ - ψ θ ‖ξ‖).re)^2 ∂μ
    (∀ θ, Real.sqrt (κ * ∫ ξ : E, ‖P θ ‖ξ‖ - Φ ‖ξ‖‖^2 ∂μ) ≤ τ) →
      Integrable A ω ∧ Integrable a ω ∧
        ∀ᵐ θ ∂ω, Integrable (fun ξ : E => ‖P θ ‖ξ‖ - ψ θ ‖ξ‖‖^2) μ := by
  intro E μ B b ν σ S e h ω Θ ψ Φ P κ A a hNorm
  obtain ⟨hY,_,hΨ,hψM,hΦ,hΦE,hω⟩ :=
    manuscript_actual_indicator_profile_energies_for_defect X hX hHalf hTop
  let _ : IsFiniteMeasure ω := hω
  let Y := fun θ : S => κ * ∫ ξ : E, ‖ψ θ ‖ξ‖‖^2 ∂μ
  change Integrable Y ω at hY
  change ∀ᵐ θ ∂ω, Integrable (fun ξ : E => ‖ψ θ ‖ξ‖‖^2) μ at hΨ
  change Integrable (fun ξ : E => ‖Φ ‖ξ‖‖^2) μ at hΦ
  change κ * (∫ ξ : E, ‖Φ ‖ξ‖‖^2 ∂μ) = 1 at hΦE
  have hPM : Measurable (fun p : S × E => P p.1 ‖p.2‖) :=
    manuscript_polynomial_literal_profile_joint_measurable d r (e : E) b⁻¹ q hq
  let Z := fun p : S × E => P p.1 ‖p.2‖ - ψ p.1 ‖p.2‖
  have hZM : Measurable Z := hPM.sub hψM
  have hAM : Measurable A :=
    measurable_const.mul (hZM.norm.pow_const (2 : ℕ)).stronglyMeasurable.integral_prod_right'.measurable
  have hReM : Measurable (fun p : S × E => ((Z p).re)^2) :=
    (Complex.continuous_re.measurable.comp hZM).pow_const (2 : ℕ)
  have haM : Measurable a :=
    measurable_const.mul hReM.stronglyMeasurable.integral_prod_right'.measurable
  have hκ : 0 ≤ κ := mul_nonneg ENNReal.toReal_nonneg
    (inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _))
  have hAn (θ : S) : 0 ≤ A θ := mul_nonneg hκ (integral_nonneg fun _ => sq_nonneg _)
  have han (θ : S) : 0 ≤ a θ := mul_nonneg hκ (integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨_,_,hCenter⟩ := manuscript_centered_radial_coefficients_le_literal_profile_norm d r e
  let M := fun θ : S => 2*τ^2+4+4*Y θ
  have hM : Integrable M ω := (integrable_const (2*τ^2+4)).add (hY.const_mul 4)
  have hAE : ∀ᵐ θ ∂ω, Integrable (fun ξ : E => ‖Z (θ,ξ)‖^2) μ ∧ A θ ≤ M θ := by
    filter_upwards [hΨ] with θ hθ
    let u := fun ξ : E => ‖P θ ‖ξ‖ - Φ ‖ξ‖‖^2
    let w := fun ξ : E => ‖Φ ‖ξ‖‖^2
    let y := fun ξ : E => ‖ψ θ ‖ξ‖‖^2
    let D := fun ξ : E => 2*u ξ + 4*w ξ + 4*y ξ
    have hu : Integrable u μ := (hCenter (q θ)).1
    have hD : Integrable D μ := ((hu.const_mul 2).add (hΦ.const_mul 4)).add (hθ.const_mul 4)
    have hPt (ξ : E) : ‖Z (θ,ξ)‖^2 ≤ D ξ := by
      set p := P θ ‖ξ‖
      set v := Φ ‖ξ‖
      set s := ψ θ ‖ξ‖
      have hT : ‖p-s‖ ≤ ‖p-v‖ + (‖v‖+‖s‖) := by
        calc
          ‖p-s‖ = ‖(p-v)+(v-s)‖ :=
            congrArg (fun z : ℂ => ‖z‖) (sub_add_sub_cancel p v s).symm
          ‖(p-v)+(v-s)‖ ≤ ‖p-v‖+‖v-s‖ := norm_add_le (p-v) (v-s)
          _ ≤ ‖p-v‖+(‖v‖+‖s‖) := by
            have hTri : ‖v-s‖ ≤ ‖v‖+‖s‖ := norm_sub_le v s
            linarith only [hTri]
      have hSq := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _)
        (add_nonneg (norm_nonneg _) (norm_nonneg _)))).mpr hT
      change ‖p-s‖^2 ≤ 2*‖p-v‖^2 + 4*‖v‖^2 + 4*‖s‖^2
      nlinarith only [hSq, sq_nonneg (‖p-v‖-(‖v‖+‖s‖)), sq_nonneg (‖v‖-‖s‖)]
    have hZi : Integrable (fun ξ : E => ‖Z (θ,ξ)‖^2) μ :=
      hD.mono' ((hZM.comp (measurable_const.prodMk measurable_id)).norm.pow_const
        (2 : ℕ)).aestronglyMeasurable
        (ae_of_all _ fun ξ => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hPt ξ)
    have hUn : 0 ≤ κ * ∫ ξ, u ξ ∂μ := mul_nonneg hκ (integral_nonneg fun _ => sq_nonneg _)
    have hUT : κ * (∫ ξ, u ξ ∂μ) ≤ τ^2 := by
      have hNormθ : Real.sqrt (κ * ∫ ξ, u ξ ∂μ) ≤ τ := hNorm θ
      have hZ := (sq_le_sq₀ (Real.sqrt_nonneg _) hτ).mpr hNormθ
      rw [Real.sq_sqrt hUn] at hZ
      exact hZ
    refine ⟨hZi,?_⟩
    calc
      _ ≤ κ * ∫ ξ, D ξ ∂μ :=
        mul_le_mul_of_nonneg_left (integral_mono hZi hD hPt) hκ
      _ = 2 * (κ * ∫ ξ, u ξ ∂μ) + 4 + 4 * Y θ := by
        change κ * (∫ ξ, (2*u ξ+4*w ξ)+4*y ξ ∂μ) = _
        have hUi : Integrable (fun ξ : E => 2*u ξ) μ := hu.const_mul 2
        have hWi : Integrable (fun ξ : E => 4*w ξ) μ := hΦ.const_mul 4
        have hYi : Integrable (fun ξ : E => 4*y ξ) μ := hθ.const_mul 4
        have hAdd1 : (∫ ξ : E, (2*u ξ+4*w ξ)+4*y ξ ∂μ) =
            (∫ ξ : E, 2*u ξ+4*w ξ ∂μ) + ∫ ξ : E, 4*y ξ ∂μ :=
          integral_add (hUi.add hWi) hYi
        have hAdd2 : (∫ ξ : E, 2*u ξ+4*w ξ ∂μ) =
            (∫ ξ : E, 2*u ξ ∂μ) + ∫ ξ : E, 4*w ξ ∂μ := integral_add hUi hWi
        rw [hAdd1,hAdd2]
        simp only [integral_const_mul]
        have hw : κ * (∫ ξ, w ξ ∂μ) = 1 := hΦE
        calc
          _ = 2*(κ*(∫ ξ, u ξ ∂μ)) + 4*(κ*(∫ ξ, w ξ ∂μ)) +
            4*(κ*(∫ ξ, y ξ ∂μ)) := by ring
          _ = _ := by rw [hw]; ring
      _ ≤ _ := by
        change 2*(κ*∫ ξ, u ξ ∂μ)+4+4*Y θ ≤ 2*τ^2+4+4*Y θ
        linarith only [hUT]
  have hAI : Integrable A ω := hM.mono' hAM.aestronglyMeasurable
    (by filter_upwards [hAE] with θ hθ; rw [Real.norm_of_nonneg (hAn θ)]; exact hθ.2)
  have haLe : ∀ᵐ θ ∂ω, a θ ≤ A θ := by
    filter_upwards [hAE] with θ hθ
    have hR (ξ : E) : ((Z (θ,ξ)).re)^2 ≤ ‖Z (θ,ξ)‖^2 := by
      rw [← sq_abs ((Z (θ,ξ)).re)]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (Complex.abs_re_le_norm _)
    exact mul_le_mul_of_nonneg_left
      (integral_mono_of_nonneg (ae_of_all _ fun ξ => sq_nonneg ((Z (θ,ξ)).re)) hθ.1
        (ae_of_all _ hR)) hκ
  have haI : Integrable a ω := hAI.mono' haM.aestronglyMeasurable
    (by filter_upwards [haLe] with θ hθ; rw [Real.norm_of_nonneg (han θ)]; exact hθ)
  exact ⟨hAI,haI,hAE.mono fun _ hp => hp.1⟩

end TuranConvex
