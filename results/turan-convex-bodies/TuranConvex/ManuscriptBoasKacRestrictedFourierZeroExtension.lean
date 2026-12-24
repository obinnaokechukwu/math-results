module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import TuranConvex.ManuscriptBoasKacRestrictedFourierCoordinate
import TuranConvex.ManuscriptBoasKacRealLinePositivePhaseContinuity

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_boaskac_extend_restricted_Lp2_by_zero_exact_fourier
    (x : Lp ℂ 2 manuscript_boaskac_line_measure) :
    ∃ g : ℝ → ℂ, Function.support g ⊆ Icc (-1) 1 ∧ Integrable g ∧ MemLp g 2 volume ∧
      (∀ t : ℝ, (∫ s : ℝ, g s * Complex.exp ((-(s*t) : ℝ) * Complex.I)) =
        ∫ s : ℝ, x s * Complex.exp ((-(s*t) : ℝ) * Complex.I) ∂manuscript_boaskac_line_measure) ∧
      Continuous (fun t : ℝ => ∫ s : ℝ, g s * Complex.exp ((-(s*t) : ℝ) * Complex.I)) := by
  let A : Set ℝ := Icc (-1) 1
  let μ := manuscript_boaskac_line_measure
  let g : ℝ → ℂ := A.indicator x
  let _ : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Icc (-1) 1
  have hA : MeasurableSet A := measurableSet_Icc
  have hX₂ : MemLp (fun s : ℝ => x s) 2 μ := Lp.memLp x
  have hX₁ : Integrable (fun s : ℝ => x s) μ := hX₂.integrable (by norm_num)
  have hg₁ : Integrable g := (integrable_indicator_iff hA).2 hX₁
  have hg₂ : MemLp g 2 volume := (memLp_indicator_iff_restrict hA.nullMeasurableSet).2 hX₂
  have H (t : ℝ) : (∫ s : ℝ, g s * Complex.exp ((-(s*t) : ℝ) * Complex.I)) =
        ∫ s : ℝ, x s * Complex.exp ((-(s*t) : ℝ) * Complex.I) ∂μ := by
    change _ = ∫ s : ℝ, x s * Complex.exp ((-(s*t) : ℝ) * Complex.I) ∂volume.restrict A
    rw [← integral_indicator hA]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by
      by_cases hs : s ∈ A
      · simp only [g,indicator_of_mem hs]
      · simp only [g,indicator_of_notMem hs,zero_mul]
  refine ⟨g,?_,hg₁,hg₂,H,?_⟩
  · intro s hs
    by_contra hn
    exact hs (indicator_of_notMem hn _)
  · refine ((manuscript_actual_real_line_positive_phase_continuous g hg₁).comp continuous_neg).congr ?_
    intro t
    apply integral_congr_ae
    exact ae_of_all _ fun s => by
      change g s * Complex.exp ((s*(-t) : ℝ) * Complex.I) =
        g s * Complex.exp ((-(s*t) : ℝ) * Complex.I)
      rw [mul_neg]

end TuranConvex
