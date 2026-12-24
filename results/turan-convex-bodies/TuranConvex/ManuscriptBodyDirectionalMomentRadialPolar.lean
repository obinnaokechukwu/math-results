module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TuranConvex.ManuscriptActualWeightedPolarRadialProfileIntegral
import TuranConvex.ManuscriptUnitBallNormMoment
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

open MeasureTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace

namespace TuranConvex

/-- Literal directional moments through the physical body's actual radial ray
chart. The prefactor is that of normalized sphere probability; the exponent
is the true dimension plus the input power. Use n=2j for §6 lines 1011–1016. -/
public theorem manuscript_body_directional_moment_radial_polar
    {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin (d+1)))) (hX : IsCompact X)
    (h0 : (0 : EuclideanSpace ℝ (Fin (d+1))) ∈ X)
    (R : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 → ℝ)
    (hRC : Continuous R) (hR : ∀ θ, 0 < R θ)
    (hRay : ∀ (θ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1) (r : ℝ),
      0 < r → (r • (θ : EuclideanSpace ℝ (Fin (d+1))) ∈ X ↔ r ≤ R θ))
    (v : EuclideanSpace ℝ (Fin (d+1))) (n : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let b := μ.real (closedBall (0 : E) 1)
    (∫ x in X, (inner ℝ v x)^n ∂μ) =
      ((d+1 : ℝ) * b / (d+1+n : ℝ)) *
        ∫ θ : sphere (0 : E) 1, (R θ)^(d+1+n) * (inner ℝ v (θ : E))^n ∂σ := by
  intro E μ ν σ b
  let T := sphere (0 : E) 1
  let B := closedBall (0 : E) 1
  let f := X.indicator (fun x : E => Complex.ofReal ((inner ℝ v x)^n))
  let h : T → ℝ := fun θ => (R θ)⁻¹
  let w := fun θ : T => Real.toNNReal (((h θ)^(d+1))⁻¹)
  let L := fun θ : T => ∫ x : E, f ((‖x‖ / h θ) • (θ : E)) ∂μ
  let M : ℝ := (d+1 : ℝ)*b / (d+1+n : ℝ)
  let c := fun θ : T => (R θ)^n * (inner ℝ v (θ : E))^n
  let Z := fun θ : T => (R θ)^(d+1+n) * (inner ℝ v (θ : E))^n
  have hXm := hX.isClosed.measurableSet
  have hFc : Continuous (fun x : E => Complex.ofReal ((inner ℝ v x)^n)) :=
    Complex.continuous_ofReal.comp ((continuous_const.inner continuous_id).pow n)
  have hf : Integrable f μ :=
    (integrable_indicator_iff hXm).mpr (hFc.continuousOn.integrableOn_compact hX)
  have hhC : Continuous h := hRC.inv₀ (fun θ => (hR θ).ne')
  have hh (θ : T) : 0 < h θ := inv_pos.mpr (hR θ)
  have hMem (θ : T) (x : E) : (‖x‖ / h θ) • (θ : E) ∈ X ↔ x ∈ B := by
    change (‖x‖ / (R θ)⁻¹) • (θ : E) ∈ X ↔ x ∈ B
    rw [div_inv_eq_mul]
    by_cases hx : x = 0
    · subst x
      simp [B,h0]
    · have hp : 0 < ‖x‖ * R θ := mul_pos (norm_pos_iff.mpr hx) (hR θ)
      rw [hRay θ _ hp,show x ∈ B ↔ ‖x‖ ≤ 1 from mem_closedBall_zero_iff]
      simpa only [one_mul] using
        (mul_le_mul_iff_left₀ (hR θ) : ‖x‖ * R θ ≤ 1 * R θ ↔ ‖x‖ ≤ 1)
  have hLP (θ : T) : L θ = ((c θ * M : ℝ) : ℂ) := by
    have hF : (fun x : E => f ((‖x‖ / h θ) • (θ : E))) =
        B.indicator (fun x : E => Complex.ofReal (c θ * ‖x‖^n)) := by
      funext x
      change X.indicator (fun y : E => Complex.ofReal ((inner ℝ v y)^n))
          ((‖x‖ / h θ) • (θ : E)) = _
      by_cases hx : x ∈ B
      · rw [indicator_of_mem ((hMem θ x).2 hx),indicator_of_mem hx]
        apply congrArg Complex.ofReal
        change (inner ℝ v ((‖x‖ / (R θ)⁻¹) • (θ : E)))^n =
          ((R θ)^n * (inner ℝ v (θ : E))^n) * ‖x‖^n
        rw [div_inv_eq_mul,real_inner_smul_right,mul_pow,mul_pow]
        ac_rfl
      · rw [indicator_of_notMem (fun hxX => hx ((hMem θ x).1 hxX)),
            indicator_of_notMem hx]
    have hU : (∫ x in B, ‖x‖^n ∂μ) = M := manuscript_unit_ball_norm_pow_integral d n
    change (∫ x : E, f ((‖x‖ / h θ) • (θ : E)) ∂μ) = _
    rw [hF,integral_indicator measurableSet_closedBall,integral_complex_ofReal,integral_const_mul,hU]
  have hwM : Measurable w :=
    (continuous_real_toNNReal.comp ((hhC.pow (d+1)).inv₀
      (fun θ => pow_ne_zero _ (hh θ).ne'))).measurable
  have hw (θ : T) : (w θ : ℝ) = (R θ)^(d+1) := by
    change (Real.toNNReal ((((R θ)⁻¹)^(d+1))⁻¹) : ℝ) = _
    rw [inv_pow,inv_inv,Real.coe_toNNReal _ (pow_nonneg (hR θ).le _)]
  have hW (θ : T) : w θ • L θ = ((Z θ * M : ℝ) : ℂ) := by
    rw [hLP θ,NNReal.smul_def,hw θ,Complex.real_smul,← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    change (R θ)^(d+1) * (((R θ)^n * (inner ℝ v (θ : E))^n) * M) =
      ((R θ)^(d+1+n) * (inner ℝ v (θ : E))^n) * M
    have hPow : (R θ)^(d+1+n) = (R θ)^(d+1) * (R θ)^n := pow_add _ _ _
    rw [hPow]
    ac_rfl
  have H := (manuscript_actual_weighted_polar_radial_profile_integral f hf h hhC hh).2
  change (∫ θ, L θ ∂(σ.withDensity (fun θ => (w θ : ℝ≥0∞)))) = ∫ x, f x ∂μ at H
  rw [integral_withDensity_eq_integral_smul hwM] at H
  have hCC : ((∫ θ, Z θ * M ∂σ : ℝ) : ℂ) = ((∫ x in X, (inner ℝ v x)^n ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    calc
      _ = ∫ θ, w θ • L θ ∂σ :=
        integral_congr_ae (ae_of_all _ fun θ => (hW θ).symm)
      _ = ∫ x, f x ∂μ := H
      _ = _ := by
        change (∫ x, X.indicator (fun y : E => Complex.ofReal ((inner ℝ v y)^n)) x ∂μ) = _
        rw [integral_indicator hXm,integral_complex_ofReal]
  have hReal := congrArg Complex.re hCC
  simp only [Complex.ofReal_re,integral_mul_const] at hReal
  change (∫ x in X, (inner ℝ v x)^n ∂μ) = M * (∫ θ : T, Z θ ∂σ)
  exact hReal.symm.trans (mul_comm _ _)

end TuranConvex
