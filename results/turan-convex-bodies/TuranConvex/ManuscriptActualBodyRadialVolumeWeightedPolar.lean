module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TuranConvex.ManuscriptActualWeightedPolarRadialProfileIntegral

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace TuranConvex

/-- Actual normalized Haar sphere probability and volume of the same compact
body with its actual positive continuous radial function. No cone identity input. -/
public theorem manuscript_actual_body_radial_volume_weighted_polar
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (h0 : (0 : EuclideanSpace ℝ (Fin (d+1))) ∈ K)
    (R : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 → ℝ)
    (hRC : Continuous R) (hR : ∀ θ, 0 < R θ)
    (hray : ∀ (θ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1) (r : ℝ),
      0 < r → (r • (θ : EuclideanSpace ℝ (Fin (d+1))) ∈ K ↔ r ≤ R θ)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let b := μ.real (closedBall (0 : E) 1)
    σ univ = 1 ∧ 0 < b ∧ μ K ≠ ∞ ∧
      μ.real K / b = ∫ θ, (R θ)^(d+1) ∂σ := by
  intro E μ ν σ b
  let T := sphere (0 : E) 1
  let B := closedBall (0 : E) 1
  let f := K.indicator (fun _ : E => (1 : ℂ))
  let h : T → ℝ := fun θ => (R θ)⁻¹
  let w : T → ℝ≥0 := fun θ => Real.toNNReal (((h θ)^(d+1))⁻¹)
  let L : T → ℂ := fun θ => ∫ x : E, f ((‖x‖ / h θ) • (θ : E)) ∂μ
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hKf : μ K ≠ ∞ := hK.measure_ne_top
  have hf : Integrable f μ :=
    (integrable_indicator_iff hKm).mpr (integrableOn_const hKf)
  have hhC : Continuous h := hRC.inv₀ (fun θ => (hR θ).ne')
  have hh (θ : T) : 0 < h θ := inv_pos.mpr (hR θ)
  have hb : 0 < b :=
    ENNReal.toReal_pos (measure_closedBall_pos μ (0 : E) zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  have hν0 : ν univ ≠ 0 := by
    rw [ne_eq, Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  have hνf : ν univ ≠ ∞ := (measure_lt_top ν univ).ne
  have hσ : σ univ = 1 := by
    change ((ν univ)⁻¹ • ν) univ = 1
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hν0 hνf]
  have hMem (θ : T) (x : E) : (‖x‖ / h θ) • (θ : E) ∈ K ↔ x ∈ B := by
    change (‖x‖ / (R θ)⁻¹) • (θ : E) ∈ K ↔ x ∈ B
    rw [div_inv_eq_mul]
    by_cases hx : x = 0
    · subst x
      simp [B, h0]
    · have hp : 0 < ‖x‖ * R θ := mul_pos (norm_pos_iff.mpr hx) (hR θ)
      rw [hray θ _ hp, show x ∈ B ↔ ‖x‖ ≤ 1 from mem_closedBall_zero_iff]
      simpa only [one_mul] using
        (mul_le_mul_iff_left₀ (hR θ) : ‖x‖ * R θ ≤ 1 * R θ ↔ ‖x‖ ≤ 1)
  have hL (θ : T) : L θ = (b : ℂ) := by
    have hPoint : (fun x : E => f ((‖x‖ / h θ) • (θ : E))) =
        B.indicator (fun _ : E => (1 : ℂ)) := by
      funext x
      by_cases hx : x ∈ B
      · have hk := (hMem θ x).2 hx
        simp [f, hk, hx]
      · have hk : (‖x‖ / h θ) • (θ : E) ∉ K := fun hk => hx ((hMem θ x).1 hk)
        simp [f, hk, hx]
    change (∫ x : E, f ((‖x‖ / h θ) • (θ : E)) ∂μ) = (b : ℂ)
    rw [hPoint, integral_indicator_const _ measurableSet_closedBall]
    simp [b, Complex.real_smul]
  have hKint : (∫ x, f x ∂μ) = (μ.real K : ℂ) := by
    change (∫ x, K.indicator (fun _ : E => (1 : ℂ)) x ∂μ) = _
    rw [integral_indicator_const _ hKm]
    simp [Complex.real_smul]
  have hwM : Measurable w :=
    (continuous_real_toNNReal.comp ((hhC.pow (d+1)).inv₀
      (fun θ => pow_ne_zero _ (hh θ).ne'))).measurable
  have hw (θ : T) : (w θ : ℝ) = (R θ)^(d+1) := by
    change (Real.toNNReal ((((R θ)⁻¹)^(d+1))⁻¹) : ℝ) = _
    rw [inv_pow, inv_inv, Real.coe_toNNReal _ (pow_nonneg (hR θ).le _)]
  have H := (manuscript_actual_weighted_polar_radial_profile_integral f hf h hhC hh).2
  change (∫ θ, L θ ∂(σ.withDensity (fun θ => (w θ : ℝ≥0∞)))) = ∫ x, f x ∂μ at H
  rw [hKint, integral_withDensity_eq_integral_smul hwM] at H
  have hC : ((∫ θ, (R θ)^(d+1) * b ∂σ : ℝ) : ℂ) = (μ.real K : ℂ) := by
    rw [← integral_complex_ofReal]
    calc
      _ = ∫ θ, w θ • L θ ∂σ := by
        apply integral_congr_ae
        apply ae_of_all
        intro θ
        change (((R θ)^(d+1) * b : ℝ) : ℂ) = w θ • L θ
        rw [hL θ, NNReal.smul_def, hw θ, Complex.real_smul, Complex.ofReal_mul]
      _ = _ := H
  have hReal : (∫ θ, (R θ)^(d+1) ∂σ) * b = μ.real K := by
    have h := congrArg Complex.re hC
    simp only [Complex.ofReal_re] at h
    simpa only [integral_mul_const] using h
  refine ⟨hσ, hb, hKf, ?_⟩
  rw [← hReal, mul_div_cancel_right₀ _ hb.ne']

end TuranConvex
