module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TuranConvex.ManuscriptActualComparisonSupportBounds
import TuranConvex.ManuscriptActualNormalizedIndicatorPolarLineEnergyAE
import TuranConvex.ManuscriptActualWeightedPolarRadialProfileIntegral
import TuranConvex.ManuscriptLiteralNormalizedProfileParseval
import TuranConvex.CompareShapeVariationLiteralFourierContinuousBounded
import TuranConvex.ManuscriptBallPolynomialLiteralFourierRadial
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.NormNum

open MeasureTheory Metric Set
open scoped ENNReal

namespace TuranConvex

/-- Literal indicator profile energy and finiteness of the baseline: exact
angular norm b/|X|, and the actual unit-ball distinguished profile has norm one. -/
public theorem manuscript_actual_indicator_profile_energies_for_defect
    {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin (d+1)))) (hX : IsCompact X)
    (hHalf : closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) (1/2) ⊆ X)
    (hTop : X ⊆ closedBall 0 2) :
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
    let κ := (b * ((2 * Real.pi)^(d+1))⁻¹)
    let Y := fun θ => κ * ∫ ξ : E, ‖ψ θ ‖ξ‖‖^2 ∂μ
    Integrable Y ω ∧ (∫ θ, Y θ ∂ω) = b / μ.real X ∧
      (∀ᵐ θ ∂ω, Integrable (fun ξ : E => ‖ψ θ ‖ξ‖‖^2) μ) ∧
      Measurable (fun p : S × E => ψ p.1 ‖p.2‖) ∧
      Integrable (fun ξ : E => ‖Φ ‖ξ‖‖^2) μ ∧
      κ * (∫ ξ : E, ‖Φ ‖ξ‖‖^2 ∂μ) = 1 ∧ IsFiniteMeasure ω := by
  intro E μ B b ν σ S e h ω Θ ψ Φ κ Y
  have hb : 0 < b := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0 : E) zero_lt_one).ne'
    (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  have hx : 0 < μ.real X := ENNReal.toReal_pos
    ((measure_closedBall_pos μ (0 : E) (by norm_num : (0 : ℝ) < 1/2)).trans_le
      (measure_mono hHalf)).ne' hX.measure_lt_top.ne
  have hH := manuscript_actual_comparison_support_bounds X hX hHalf hTop
  have hPos (θ : S) : 0 < h θ :=
    (by norm_num : (0 : ℝ) < 1/2).trans_le (hH.2 θ).1
  let D := X.indicator (fun _ : E => (↑((μ.real X)⁻¹) : ℂ))
  have hXm : NullMeasurableSet X μ := hX.isClosed.measurableSet.nullMeasurableSet
  have hDI : Integrable D := memLp_one_iff_integrable.1
    (memLp_indicator_const 1 hXm _ (.inr hX.measure_lt_top.ne))
  have hD₂ : MemLp D 2 μ := memLp_indicator_const 2 hXm _ (.inr hX.measure_lt_top.ne)
  have hΘC : Continuous Θ := (compareShapeVariation_literalFourier_continuous_bounded D hDI).1
  obtain ⟨hΘI₀,hΘE₀⟩ := manuscript_literal_normalized_profile_parseval D hDI hD₂ 1 zero_lt_one
  have hΘI : Integrable (fun ξ : E => ‖Θ ξ‖^2) μ := by
    simpa only [inv_one,Complex.ofReal_one,one_mul] using hΘI₀
  have hΘE : (∫ ξ, ‖D ξ‖^2 ∂μ) = ((2*Real.pi)^(d+1))⁻¹ * ∫ ξ, ‖Θ ξ‖^2 ∂μ := by
    simpa only [inv_one,Complex.ofReal_one,one_mul] using hΘE₀
  have hDsq : (∫ ξ, ‖D ξ‖^2 ∂μ) = (μ.real X)⁻¹ := by
    calc
      _ = ∫ ξ in X, ((μ.real X)⁻¹)^2 ∂μ := by
        rw [← integral_indicator hX.isClosed.measurableSet]
        apply integral_congr_ae
        refine ae_of_all _ fun ξ => ?_
        by_cases hξ : ξ ∈ X
        · simp only [D,indicator_of_mem hξ,Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hx.le)]
        · simp only [D,indicator_of_notMem hξ,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
      _ = (μ.real X) * ((μ.real X)⁻¹)^2 := by
        rw [setIntegral_const, smul_eq_mul]
      _ = _ := by rw [pow_two, ← mul_assoc,mul_inv_cancel₀ hx.ne',one_mul]
  obtain ⟨hAI,hAE⟩ := manuscript_actual_weighted_polar_radial_profile_integral
    (fun ξ : E => Complex.ofReal (‖Θ ξ‖^2)) hΘI.ofReal h hH.1 hPos
  let A := fun θ : S => ∫ ξ : E, ‖ψ θ ‖ξ‖‖^2 ∂μ
  have hAeq : (fun θ : S => ∫ ξ : E, Complex.ofReal (‖ψ θ ‖ξ‖‖^2) ∂μ) =
      fun θ => (A θ : ℂ) := by
    funext θ
    exact integral_complex_ofReal
  change Integrable (fun θ : S => ∫ ξ : E, Complex.ofReal (‖ψ θ ‖ξ‖‖^2) ∂μ) ω at hAI
  change (∫ θ : S, ∫ ξ : E, Complex.ofReal (‖ψ θ ‖ξ‖‖^2) ∂μ ∂ω) = ∫ ξ : E, Complex.ofReal (‖Θ ξ‖^2) ∂μ at hAE
  rw [hAeq] at hAI hAE
  rw [integral_complex_ofReal,integral_complex_ofReal] at hAE
  have hAE' := Complex.ofReal_injective hAE
  have hY : Integrable Y ω ∧ (∫ θ, Y θ ∂ω) = b / μ.real X := by
    refine ⟨(Integrable.iff_ofReal.mpr hAI).const_mul κ, ?_⟩
    change (∫ θ, κ * A θ ∂ω) = _
    rw [integral_const_mul,hAE']
    change (b * ((2*Real.pi)^(d+1))⁻¹) * (∫ ξ, ‖Θ ξ‖^2 ∂μ) = _
    rw [mul_assoc, ← hΘE,hDsq,div_eq_mul_inv]
  have hPψ := manuscript_actual_normalized_indicator_polar_line_L2_ae X hX hPos
  have hRow : ∀ᵐ θ ∂ω, Integrable (fun ξ : E => ‖ψ θ ‖ξ‖‖^2) μ := by
    apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous σ _).ae_le
    filter_upwards [hPψ] with θ hθ
    apply (integrable_fun_norm_addHaar μ (f := fun t : ℝ => ‖ψ θ t‖^2)).mpr
    have hDim : Module.finrank ℝ E - 1 = d :=
      (congrArg (fun n : ℕ => n-1) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d+1))).trans
        (Nat.add_sub_cancel d 1)
    simpa only [hDim,smul_eq_mul,ψ,div_eq_mul_inv,mul_comm _ ((h θ)⁻¹)] using hθ
  have hΨ : Measurable (fun p : S × E => ψ p.1 ‖p.2‖) :=
    hΘC.measurable.comp ((measurable_snd.norm.div (hH.1.measurable.comp measurable_fst)).smul
      (measurable_subtypeVal.comp measurable_fst))
  let D0 := B.indicator (fun _ : E => (1 : ℂ))
  have hBtop : μ B ≠ ∞ := (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  have hD0I : Integrable D0 := memLp_one_iff_integrable.1
    (memLp_indicator_const 1 measurableSet_closedBall.nullMeasurableSet _ (.inr hBtop))
  have hD0₂ : MemLp D0 2 μ :=
    memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet _ (.inr hBtop)
  have hD0form : D0 = manuscriptBallPolynomialDensity (d+1) 0 (fun _ => 1) := by
    funext x
    change B.indicator (fun _ : E => (1 : ℂ)) x =
      B.indicator (fun y => Complex.ofReal (manuscriptBallPolynomial (fun _ : Fin 1 => 1) y)) x
    apply congrArg (fun f : E → ℂ => B.indicator f x)
    funext y
    simp [manuscriptBallPolynomial]
  have heS : (e : E) ∈ sphere (0 : E) 1 := e.property
  have hQeq : (fun ξ : E => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier D0 ξ) = fun ξ => Φ ‖ξ‖ := by
    funext ξ
    change Complex.ofReal b⁻¹ * compareShapeVariation_manuscriptLiteralFourier D0 ξ =
      Complex.ofReal b⁻¹ * compareShapeVariation_manuscriptLiteralFourier D0 (‖ξ‖ • (e : E))
    rw [hD0form, manuscript_ball_polynomial_literal_Fourier_radial (d+1) 0 (fun _ => 1)
      (e : E) (mem_sphere_zero_iff_norm.mp heS) ξ]
  obtain ⟨hΦI,hΦE⟩ := manuscript_literal_normalized_profile_parseval D0 hD0I hD0₂ b hb
  change Integrable (fun ξ : E => ‖Complex.ofReal b⁻¹ *
    compareShapeVariation_manuscriptLiteralFourier D0 ξ‖^2) μ at hΦI
  change (∫ ξ, ‖D0 ξ‖^2 ∂μ) =
    b * (κ * ∫ ξ : E, ‖Complex.ofReal b⁻¹ * compareShapeVariation_manuscriptLiteralFourier D0 ξ‖^2 ∂μ) at hΦE
  have hD0sq : (∫ ξ, ‖D0 ξ‖^2 ∂μ) = b := by
    calc
      _ = ∫ ξ in B, (1 : ℝ) ∂μ := by
        rw [← integral_indicator measurableSet_closedBall]
        apply integral_congr_ae
        refine ae_of_all _ fun ξ => ?_
        change ‖B.indicator (fun _ : E => (1 : ℂ)) ξ‖^2 = B.indicator (fun _ : E => (1 : ℝ)) ξ
        by_cases hξ : ξ ∈ B
        · simp only [indicator_of_mem hξ,norm_one,one_pow]
        · simp only [indicator_of_notMem hξ,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
      _ = _ := by rw [setIntegral_const,smul_eq_mul,mul_one]
  have hPowEq : (fun ξ : E => ‖Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier D0 ξ‖^2) =
        fun ξ => ‖Φ ‖ξ‖‖^2 :=
    funext fun ξ => congrArg (fun z : ℂ => ‖z‖^2) (congrFun hQeq ξ)
  rw [hPowEq] at hΦI hΦE
  have hΦsq : (κ * ∫ ξ : E, ‖Φ ‖ξ‖‖^2 ∂μ) = 1 := by
    rw [hD0sq] at hΦE
    exact mul_left_cancel₀ hb.ne' (hΦE.symm.trans (mul_one b).symm)
  have hν0 : ν univ ≠ 0 := by
    rw [ne_eq,Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  let _ : IsProbabilityMeasure σ := ⟨by
    change ((ν univ)⁻¹ • ν) univ = 1
    rw [smul_apply,smul_eq_mul,mul_comm,ENNReal.mul_inv_cancel hν0 (measure_ne_top ν univ)]⟩
  have hW (θ : S) : ↑(Real.toNNReal (((h θ)^(d+1))⁻¹)) ≤ (↑(2^(d+1) : NNReal) : ENNReal) := by
    have hlow := (hH.2 θ).1
    have hInv : (h θ)⁻¹ ≤ 2 := by
      rw [← one_div]
      exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1/2) hlow).trans_eq (by norm_num)
    rw [ENNReal.coe_le_coe, ← Real.toNNReal_coe (r := (2^(d+1) : NNReal))]
    apply Real.toNNReal_mono
    rw [← inv_pow, NNReal.coe_pow, NNReal.coe_ofNat]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hPos θ).le) hInv _
  have hFin : IsFiniteMeasure ω := ⟨by
    rw [show ω = _ from rfl, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact (lintegral_mono hW).trans_lt (by simp)⟩
  exact ⟨hY.1,hY.2,hRow,hΨ,hΦI,hΦsq,hFin⟩

end TuranConvex
