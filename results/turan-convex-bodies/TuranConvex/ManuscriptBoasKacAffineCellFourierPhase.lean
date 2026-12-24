module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_boaskac_cell_fourier_affine (b δ t : ℝ) (hδ : 0 < δ) :
    (∫ s in Ico b (b+δ), Complex.exp ((-(s*t) : ℝ) * Complex.I)) =
      (δ : ℂ) * Complex.exp ((-(b*t) : ℝ) * Complex.I) *
        (∫ u in (0 : ℝ)..1, Complex.exp ((-(u*(δ*t)) : ℝ) * Complex.I)) := by
  let F (s : ℝ) : ℂ := Complex.exp ((-(s*t) : ℝ) * Complex.I)
  let G (u : ℝ) : ℂ := Complex.exp ((-(u*(δ*t)) : ℝ) * Complex.I)
  let B : ℂ := F b
  have hCell : (∫ s in Ico b (b+δ), F s) =
      δ • (∫ u in (0 : ℝ)..1, F (b+δ*u)) := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      (by linarith only [hδ] : b ≤ b+δ)]
    simpa only [mul_zero, add_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_add_mul
        (a := (0 : ℝ)) (b := (1 : ℝ)) F δ b).symm
  have hPhase (u : ℝ) : F (b+δ*u) = B * G u := by
    have E : (-( (b+δ*u)*t) : ℝ) = -(b*t) + -(u*(δ*t)) := by ring
    change Complex.exp ((↑(-((b+δ*u)*t)) : ℂ) * Complex.I) =
      Complex.exp ((↑(-(b*t)) : ℂ) * Complex.I) *
        Complex.exp ((↑(-(u*(δ*t))) : ℂ) * Complex.I)
    rw [E, Complex.ofReal_add, add_mul, Complex.exp_add]
  calc
    _ = δ • (∫ u in (0 : ℝ)..1, F (b+δ*u)) := hCell
    _ = δ • (∫ u in (0 : ℝ)..1, B * G u) := by
      rw [show (fun u : ℝ => F (b+δ*u)) = (fun u => B * G u) from funext hPhase]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, Complex.real_smul]
      exact (mul_assoc (δ : ℂ) B (∫ u in (0 : ℝ)..1, G u)).symm

end TuranConvex
