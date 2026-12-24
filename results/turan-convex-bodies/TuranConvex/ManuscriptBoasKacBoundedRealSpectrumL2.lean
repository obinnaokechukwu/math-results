module
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TuranConvex.ManuscriptLpTwoFromNormSquare

open MeasureTheory

namespace TuranConvex

public theorem manuscript_bounded_integrable_real_profile_complex_L1_L2
    (W : ℝ → ℝ) (hW : Integrable W) (M : ℝ) (hM : ∀ t, ‖(W t : ℂ)‖ ≤ M) :
    Integrable (fun t => (W t : ℂ)) ∧ MemLp (fun t => (W t : ℂ)) 2 volume := by
  let w (t : ℝ) : ℂ := W t
  have h₁ : Integrable w := hW.ofReal
  have hs : Integrable (fun t : ℝ => ‖w t‖ ^ 2) := by
    apply (h₁.norm.const_mul M).mono' (h₁.aestronglyMeasurable.norm.pow 2)
    apply ae_of_all
    intro t
    have H : ‖‖w t‖ ^ 2‖ ≤ M * ‖w t‖ := by
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _)
    exact H
  exact ⟨h₁, manuscript_memLp_two_of_integrable_norm_sq w h₁.aestronglyMeasurable hs⟩

end TuranConvex
