module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualOriginalSupportPositiveHomogeneous
import TuranConvex.ManuscriptActualPositiveHomogeneousRadialProfileIntegrable
import TuranConvex.ManuscriptActualOriginalPolarVolumeAndWeightMass
import TuranConvex.ManuscriptActualWeightedPolarRadialProfileIntegral
import TuranConvex.ManuscriptActualDistinguishedUnitBallRadialProfileEnergy
import TuranConvex.ManuscriptLpTwoFromNormSquare
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_actual_original_global_Omega_L2_and_mass
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hConv : Convex ℝ K) (hEven : ∀ x ∈ K, -x ∈ K)
    (hInt : (interior K).Nonempty) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0 : E) 1
    let b := μ.real B
    let κ := ((2*Real.pi)^(d+1))⁻¹
    let H := fun y : E => sSup ((fun z : E => inner ℝ z y) '' K)
    let polarK : Set E := {y | H y ≤ 1}
    let e : sphere (0 : E) 1 := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier (B.indicator (fun _ : E => (1 : ℂ))) (t • (e : E))
    let Ω := fun ξ : E => ‖Φ (H ξ)‖
    Continuous Ω ∧ MemLp Ω 2 μ ∧ κ * (∫ ξ : E, (Ω ξ)^2 ∂μ) = μ.real polarK / b^2 := by
  intro E μ B b κ H polarK e Φ Ω
  let S := sphere (0 : E) 1
  let ν := μ.toSphere
  let σ := (ν univ)⁻¹ • ν
  let ω := σ.withDensity (fun θ : S => (Real.toNNReal (((H (θ : E))^(d+1))⁻¹) : ℝ≥0∞))
  obtain ⟨hHC,hHp,hHH⟩ := manuscript_actual_original_support_positive_homogeneous K hK hConv hEven hInt
  obtain ⟨hΦC,_,hΦI,hΦMass⟩ := manuscript_actual_distinguished_unit_ball_radial_profile_energy d
  let J := ∫ ξ : E, ‖Φ ‖ξ‖‖^2 ∂μ
  have hb : 0 < b := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0 : E) zero_lt_one).ne' (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  have hΩC : Continuous Ω := (hΦC.comp hHC).norm
  have hΩI : Integrable (fun ξ : E => (Ω ξ)^2) μ :=
    manuscript_actual_positive_homogeneous_radial_profile_integrable H hHC hHp hHH
      (fun t => ‖Φ t‖^2) (hΦC.norm.pow 2) hΦI
  have hΩ₂ : MemLp Ω 2 μ := manuscript_memLp_two_of_integrable_norm_sq Ω hΩC.aestronglyMeasurable
    (hΩI.congr (ae_of_all μ fun ξ => by
      change Ω ξ ^ 2 = ‖Ω ξ‖ ^ 2
      have hn : 0 ≤ Ω ξ := norm_nonneg _
      rw [Real.norm_of_nonneg hn]))
  have hW := (manuscript_actual_weighted_polar_radial_profile_integral
    (fun ξ : E => (((Ω ξ)^2 : ℝ) : ℂ)) hΩI.ofReal
    (fun θ : S => H θ.val) (hHC.comp continuous_subtypeVal) hHp).2
  have hRow (θ : S) :
      (∫ x : E, (((Ω ((‖x‖/H θ.val) • θ.val))^2 : ℝ) : ℂ) ∂μ) = (J : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    refine ae_of_all μ fun x => ?_
    change ((‖Φ (H ((‖x‖/H θ.val) • θ.val))‖^2 : ℝ) : ℂ) =
      ((‖Φ ‖x‖‖^2 : ℝ) : ℂ)
    have hp : 0 < H θ.val := hHp θ
    have HH : H ((‖x‖/H θ.val) • θ.val) = (‖x‖/H θ.val)*H θ.val :=
      hHH _ _ (div_nonneg (norm_nonneg _) hp.le)
    rw [HH,div_mul_cancel₀ _ hp.ne']
  change (∫ θ : S, ∫ x : E, (((Ω ((‖x‖/H θ.val) • θ.val))^2 : ℝ) : ℂ) ∂μ ∂ω) =
    ∫ x : E, (((Ω x)^2 : ℝ) : ℂ) ∂μ at hW
  have hW' : (∫ _θ : S, (J : ℂ) ∂ω) = ∫ x : E, (((Ω x)^2 : ℝ) : ℂ) ∂μ := by
    rw [show (fun θ : S => ∫ x : E, (((Ω ((‖x‖/H θ.val) • θ.val))^2 : ℝ) : ℂ) ∂μ) =
      (fun _ : S => (J : ℂ)) from funext hRow] at hW
    exact hW
  have hWreal := congrArg Complex.re hW'
  have hOmega : (∫ x : E, (Ω x)^2 ∂μ) = ω.real univ * J := by
    rw [integral_const,Complex.smul_re,integral_complex_ofReal] at hWreal
    simpa only [Complex.ofReal_re,smul_eq_mul] using hWreal.symm
  have hPolar := manuscript_actual_original_polar_volume_and_weight_mass K hK hConv hEven hInt
  have hω : ω.real univ = μ.real polarK / b := hPolar.2.2.2.2
  have hκJ : κ*J = b⁻¹ := by
    apply mul_left_cancel₀ hb.ne'
    rw [← mul_assoc,hΦMass,mul_inv_cancel₀ hb.ne']
  refine ⟨hΩC,hΩ₂,?_⟩
  calc
    _ = ω.real univ*(κ*J) := by rw [hOmega]; ac_rfl
    _ = _ := by rw [hω,hκJ,pow_two,div_eq_mul_inv,div_eq_mul_inv,mul_inv,← mul_assoc]

end TuranConvex
