module
public import TuranConvex.ManuscriptActualIntegrableCompactFourierDirectionalJetMoment
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TuranConvex.ManuscriptRealLineEvenJetAndFourierPhase
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Set Metric

namespace TuranConvex

public theorem manuscript_actual_ball_supported_even_Fourier_jet_real_moment
    {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℂ) (hU : Integrable U)
    (hS : tsupport U ⊆ closedBall 0 1) (e : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    (iteratedDeriv (2*j) (fun t : ℝ =>
      compareShapeVariation_manuscriptLiteralFourier U (t • e)) 0).re =
      (-1 : ℝ)^j * ∫ x, (inner ℝ x e)^(2*j)*(U x).re := by
  let E := EuclideanSpace ℝ (Fin d)
  let B := closedBall (0 : E) 1
  let w : E → ℝ := fun x => (inner ℝ x e)^(2*j)
  let g : E → ℂ := fun x => (w x : ℂ) * U x
  let a : ℝ := (-1)^j
  have hSize (x : E) (hx : U x ≠ 0) : ‖x‖ ≤ 1 := by
    have h := hS (subset_tsupport U (Function.mem_support.mpr hx))
    rwa [mem_closedBall,dist_zero_right] at h
  have hw : Continuous w := (continuous_id.inner continuous_const).pow _
  have hwC : Continuous (fun x : E => (w x : ℂ)) := Complex.continuous_ofReal.comp hw
  have hgOn : IntegrableOn g B :=
    IntegrableOn.continuousOn_mul hwC.continuousOn hU.integrableOn (isCompact_closedBall _ _)
  have hgEq : B.indicator g = g := by
    funext x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    · have hu : U x = 0 := by
        by_contra H
        exact hx (hS (subset_tsupport U (Function.mem_support.mpr H)))
      rw [indicator_of_notMem hx]
      change 0 = (w x : ℂ) * U x
      rw [hu,mul_zero]
  have hg : Integrable g := by
    rw [← hgEq]
    exact hgOn.integrable_indicator measurableSet_closedBall
  have hEq : (∫ x : E, U x * ((↑(-inner ℝ x e) : ℂ) * Complex.I)^(2*j)) =
      ∫ x : E, (a : ℂ) * g x := by
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by
      change U x * ((↑(-inner ℝ x e) : ℂ) * Complex.I)^(2*j) =
        (((-1 : ℝ)^j : ℝ) : ℂ) * (((((inner ℝ x e)^(2*j)) : ℝ) : ℂ) * U x)
      rw [Complex.ofReal_neg,neg_mul,← mul_neg,mul_pow,
        manuscript_negative_Fourier_phase_even_power,← Complex.ofReal_pow]
      ac_rfl)
  have hRe := integral_re (𝕜 := ℂ) hg
  change (∫ x, (g x).re) = (∫ x, g x).re at hRe
  rw [manuscript_actual_integrable_compact_Fourier_directional_jet_moment U hU 1 hSize e (2*j),
    hEq,integral_const_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    ← hRe]
  apply congrArg (fun v : ℝ => a*v)
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    change ((w x : ℂ) * U x).re = w x * (U x).re
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero])

end TuranConvex
