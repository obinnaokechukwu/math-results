module
public import TuranConvex.ManuscriptActualCompactPhysicalFourierDirectionalExactMoment
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Metric

namespace TuranConvex

public theorem manuscript_actual_real_compact_Fourier_directional_jet_real_moment
    {d : ℕ} (e : EuclideanSpace ℝ (Fin (d+1))) (he : ‖e‖ = 1)
    (V : EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (hV : Continuous V) (hVC : HasCompactSupport V) (hS : tsupport V ⊆ closedBall 0 1)
    (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => compareShapeVariation_manuscriptLiteralFourier
      (fun x => (V x : ℂ)) (t • e)) 0 =
      (-Complex.I)^n * ((∫ x, V x * (inner ℝ e x)^n : ℝ) : ℂ) := by
  let D := fun x => (V x : ℂ)
  have hD : Continuous D := Complex.continuous_ofReal.comp hV
  have hSupp : Function.support D = Function.support V := by
    ext x
    change (V x : ℂ) ≠ 0 ↔ V x ≠ 0
    exact not_congr Complex.ofReal_eq_zero
  have hTS : tsupport D = tsupport V := congrArg closure hSupp
  have hDC : HasCompactSupport D := by
    change IsCompact (tsupport D)
    rw [hTS]
    exact hVC
  have hDS : tsupport D ⊆ closedBall 0 1 := by rw [hTS]; exact hS
  have H := manuscript_actual_compact_physical_Fourier_directional_exact_moment e he D hD hDC hDS n
  change iteratedDeriv n (fun t : ℝ =>
    compareShapeVariation_manuscriptLiteralFourier D (t • e)) 0 = _
  rw [H]
  calc
    _ = ∫ x, (-Complex.I)^n * ((V x * (inner ℝ e x)^n : ℝ) : ℂ) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by
        change (V x : ℂ) * (-(inner ℝ e x : ℂ) * Complex.I)^n =
          (-Complex.I)^n * ((V x * (inner ℝ e x)^n : ℝ) : ℂ)
        rw [neg_mul, ← mul_neg, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]
        ac_rfl)
    _ = _ := by
      rw [integral_const_mul]
      exact congrArg (fun w : ℂ => (-Complex.I)^n * w)
        (integral_complex_ofReal (f := fun x => V x * (inner ℝ e x)^n))

end TuranConvex
