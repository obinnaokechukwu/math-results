module
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TuranConvex.LiteralFourierManuscriptSignedEven

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_even_weighted_residual_line_mass
    (d : ℕ) (R : ℝ → ℂ) (hR : Function.Even R) :
    (∫ t : ℝ, |t|^d * ‖R t‖) =
      2 * ∫ t in Ioi (0 : ℝ), t^d * ‖R t‖ := by
  let W := fun t : ℝ => |t|^d * ‖R t‖
  have hEven : Function.Even (fun t => (W t : ℂ)) := by
    intro t
    change (↑(|-t|^d * ‖R (-t)‖) : ℂ) = ↑(|t|^d * ‖R t‖)
    rw [abs_neg,hR t]
  have h := manuscript_even_signed_ray_integral (fun t => (W t : ℂ)) hEven
  rw [integral_complex_ofReal,integral_complex_ofReal,Complex.real_smul,
    ← Complex.ofReal_mul] at h
  have hI : (∫ t in Ioi (0 : ℝ), W t) = ∫ t in Ioi (0 : ℝ), t^d * ‖R t‖ := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change |t|^d * ‖R t‖ = t^d * ‖R t‖
    rw [abs_of_pos (mem_Ioi.mp ht)]
  have hW : (∫ t, W t) = 2 * ∫ t in Ioi (0 : ℝ), W t := Complex.ofReal_injective h
  rw [hI] at hW
  exact hW

end TuranConvex
