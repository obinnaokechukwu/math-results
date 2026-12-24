module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_boaskac_exact_half_support_factor_radial_caller_inputs
    (g : ℝ → ℂ) (W : ℝ → ℝ) (hSupp : Function.support g ⊆ Icc (-1) 1)
    (hg : MemLp g 2 volume)
    (hF : ∀ t : ℝ, ‖∫ s : ℝ, g s * Complex.exp ((-(s*t) : ℝ) * Complex.I)‖^2 = W t) :
    MemLp g 2 (volume.restrict (Icc (-1 : ℝ) 1)) ∧
      ∀ t : ℝ, ‖∫ x, g x * Complex.exp (((-(x : ℂ)) * Complex.I) * (t : ℂ))
        ∂(volume.restrict (Icc (-1 : ℝ) 1))‖^2 = W t := by
  have hμ : volume.restrict (Icc (-1 : ℝ) 1) ≤ (volume : Measure ℝ) :=
    Measure.restrict_le_self
  refine ⟨hg.mono_measure hμ, ?_⟩
  intro t
  have hE (x : ℝ) : ((-(x : ℂ))*Complex.I)*(t : ℂ) =
      ((↑(-(x*t)) : ℂ)*Complex.I) := by
    push_cast
    ring
  have hI : (∫ x, g x * Complex.exp (((-(x : ℂ)) * Complex.I) * (t : ℂ))
        ∂(volume.restrict (Icc (-1 : ℝ) 1))) =
      ∫ s : ℝ, g s * Complex.exp ((-(s*t) : ℝ) * Complex.I) := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ Icc (-1 : ℝ) 1
      · rw [indicator_of_mem hx,hE]
      · have hz : g x = 0 := by
          by_contra h
          exact hx (hSupp h)
        rw [indicator_of_notMem hx]
        change (0 : ℂ) = g x * Complex.exp ((-(x*t) : ℝ)*Complex.I)
        rw [hz, zero_mul]
  rw [hI,hF]

end TuranConvex
