module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import TuranConvex.ManuscriptBoasKacLineReflectionHaar

open MeasureTheory

namespace TuranConvex

public theorem manuscript_scalar_literal_reproduction_sup_from_L1
    (F K : ℝ → ℂ) (hF : Integrable F) (B : ℝ) (hK : ∀ t, ‖K t‖ ≤ B)
    (hRep : ∀ t : ℝ, (∫ y : ℝ, F (t-y) * K y) = F t) :
    ∀ t : ℝ, ‖F t‖ ≤ B * (∫ x : ℝ, ‖F x‖) := by
  intro t
  let A : ℝ ≃ᵐ ℝ := MeasurableEquiv.subLeft t
  have hA : MeasurePreserving A (volume : Measure ℝ) volume := by
    have h := (measurePreserving_add_left (volume : Measure ℝ) t).comp
      manuscript_boas_kac_line_reflection_haar
    have heq : (fun x : ℝ => t + x) ∘ (fun x : ℝ => -x) = (A : ℝ → ℝ) := by
      funext x
      change t + -x = t-x
      rw [sub_eq_add_neg]
    rw [heq] at h
    exact h
  have hI : Integrable (fun y : ℝ => B * ‖F (t-y)‖) :=
    (hA.integrable_comp_of_integrable hF.norm).const_mul B
  have hTransport : (∫ y : ℝ, ‖F (t-y)‖) = ∫ x : ℝ, ‖F x‖ :=
    hA.integral_comp' (fun x => ‖F x‖)
  rw [← hRep t]
  calc
    ‖∫ y : ℝ, F (t-y) * K y‖ ≤ ∫ y : ℝ, B * ‖F (t-y)‖ := by
      refine norm_integral_le_of_norm_le hI (ae_of_all _ fun y => ?_)
      rw [Complex.norm_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hK y) (norm_nonneg _)
    _ = B * (∫ x : ℝ, ‖F x‖) := by
      rw [integral_const_mul, hTransport]

end TuranConvex
