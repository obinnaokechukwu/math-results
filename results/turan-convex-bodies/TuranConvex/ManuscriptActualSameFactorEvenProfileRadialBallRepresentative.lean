module
public import TuranConvex.ManuscriptScalarNegativeFourierConjReflection
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TuranConvex.ManuscriptActualCompactEvenRealFactorScalarDensity
import TuranConvex.ManuscriptActualEvenFactorResidualEnergy
import TuranConvex.ManuscriptActualEvenCompactL1ProfileRadialInverseSupport
import TuranConvex.ManuscriptActualRealRadialProfileInverseBallNormalized
import TuranConvex.ManuscriptBoasKacRealLinePositivePhaseContinuity
import Mathlib.Tactic.Linarith

open MeasureTheory Set Metric
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_actual_same_factor_even_profile_radial_ball_representative
    (d : ℕ) (g : ℝ → ℂ) (hg : Integrable g) (hSg : Function.support g ⊆ Icc (-1) 1)
    (W : ℝ → ℝ) (hWE : Function.Even W)
    (hW : IntegrableOn (fun t : ℝ => t^d * W t) (Ioi 0))
    (hSq : ∀ t, ‖manuscript_scalar_negative_fourier g t‖^2 = W t) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := closedBall (0 : E) 1
    let b := (volume : Measure E).real S
    let c := manuscript_scalar_negative_fourier g
    let a := fun t => (((c t+c (-t))/2 : ℂ).re : ℂ)
    ∃ U : E → ℂ, tsupport U ⊆ S ∧ Integrable U ∧ MemLp U 2 volume ∧
      (∀ x, (U x).im = 0) ∧ (∀ L : E ≃ₗᵢ[ℝ] E, (U ∘ L) =ᵐ[volume] U) ∧
      ∀ ξ, compareShapeVariation_manuscriptLiteralFourier U ξ = (b : ℂ) * a ‖ξ‖ := by
  intro E S b c a
  let ρ := fun x : ℝ => ((((2 : ℂ)⁻¹ * (g x + g (-x))).re : ℝ) : ℂ)
  obtain ⟨hρ,hρS,hρFT⟩ := manuscript_actual_compact_even_real_factor_scalar_density g hg hSg
  have hρE : Function.Even ρ := by
    intro x
    change ((((2 : ℂ)⁻¹ * (g (-x) + g (-(-x)))).re : ℝ) : ℂ) =
      ((((2 : ℂ)⁻¹ * (g x + g (-x))).re : ℝ) : ℂ)
    rw [neg_neg,add_comm (g (-x))]
  have hA (t : ℝ) : a t = ∫ s : ℝ, ρ s * Complex.exp ((-(s*t) : ℝ) * Complex.I) :=
    (hρFT t).symm
  have hAC : Continuous a := by
    have H : Continuous (fun t : ℝ => ∫ s : ℝ, ρ s * Complex.exp ((s*(-t) : ℝ)*Complex.I)) :=
      (manuscript_actual_real_line_positive_phase_continuous ρ hρ).comp continuous_neg
    have hEq : (fun t : ℝ => ∫ s : ℝ, ρ s * Complex.exp ((s*(-t) : ℝ)*Complex.I)) = a := by
      funext t
      rw [hA t]
      apply integral_congr_ae
      exact ae_of_all _ (fun s => by
        change ρ s * Complex.exp ((s*(-t) : ℝ)*Complex.I) =
          ρ s * Complex.exp ((-(s*t) : ℝ)*Complex.I)
        rw [mul_neg])
    rw [hEq] at H
    exact H
  have hAa (t : ℝ) : ‖a t‖^2 ≤ W t := by
    have H := (manuscript_actual_even_factor_residual_energy_majorizes_discrepancy
      (c t) (c (-t)) (W t) 0 (hSq t) ((hSq (-t)).trans (hWE t))).1
    change W t - (((c t+c (-t))/2).re)^2 + ((((c t+c (-t))/2).re)-0)^2 -
      ((((c t+c (-t))/2).re)-0)^2 =
        (((c t).im+(c (-t)).im)^2 + ((c t).re-(c (-t)).re)^2 +
          ((c t).im-(c (-t)).im)^2)/4 at H
    change ‖((((c t+c (-t))/2).re : ℝ) : ℂ)‖^2 ≤ W t
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have hN : 0 ≤ (((c t).im+(c (-t)).im)^2 + ((c t).re-(c (-t)).re)^2 +
        ((c t).im-(c (-t)).im)^2)/4 :=
      div_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (by norm_num)
    linarith only [H,hN]
  have hWA : IntegrableOn (fun t : ℝ => t^d * ‖a t‖^2) (Ioi 0) := by
    refine hW.mono'
      (((continuous_id.pow d).mul (hAC.norm.pow 2)).aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ (fun t ht => by
      change ‖t^d * ‖a t‖^2‖ ≤ t^d * W t
      have ht0 : 0 ≤ t^d := pow_nonneg (mem_Ioi.mp ht).le d
      rw [Real.norm_of_nonneg (mul_nonneg ht0 (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hAa t) ht0)
  obtain ⟨hEq,hT,hZero⟩ := manuscript_actual_even_compact_L1_profile_radial_inverse_support
    (d := d) ρ hρ hρE hρS a hA hWA
  exact manuscript_actual_real_radial_profile_supported_inverse_ball_normalized a hAC
    (fun t => Complex.conj_ofReal _) _ hEq hT hZero

end TuranConvex
