module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring
import TuranConvex.ManuscriptBoasKacAffineCellFourierPhase

open MeasureTheory Set
open scoped BigOperators

namespace TuranConvex

public theorem manuscript_boaskac_finite_step_transform_unnormalized
    (m : ℕ) (β : ℕ → ℝ) (δ : ℝ) (hδ : 0 < δ) (b : ℕ → ℂ) (t : ℝ) :
    (∫ s : ℝ, (∑ j ∈ Finset.range m, (Ico (β j) (β j+δ)).indicator (fun _ => b j) s) *
        Complex.exp ((-(s*t) : ℝ) * Complex.I)) =
      ∑ j ∈ Finset.range m, b j * (δ : ℂ) * Complex.exp ((-(β j*t) : ℝ) * Complex.I) *
        (∫ u in (0 : ℝ)..1, Complex.exp ((-(u*(δ*t)) : ℝ) * Complex.I)) := by
  let K (s : ℝ) : ℂ := Complex.exp ((-(s*t) : ℝ) * Complex.I)
  let I (j : ℕ) := Ico (β j) (β j+δ)
  let F (j : ℕ) (s : ℝ) : ℂ := (I j).indicator (fun _ => b j) s * K s
  have hK : Continuous K := by
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp ((continuous_id.mul continuous_const).neg)).mul continuous_const)
  have hF (j : ℕ) : Integrable (F j) := by
    have hf : Integrable ((I j).indicator (fun _ => b j)) :=
      (integrable_indicator_iff measurableSet_Ico).2
        (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
    refine hf.norm.mono' (hf.aestronglyMeasurable.mul hK.aestronglyMeasurable) ?_
    exact ae_of_all _ fun s => by
      change ‖(I j).indicator (fun _ => b j) s * K s‖ ≤ ‖(I j).indicator (fun _ => b j) s‖
      rw [norm_mul, show ‖K s‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]
  calc
    _ = ∫ s : ℝ, ∑ j ∈ Finset.range m, F j s :=
      integral_congr_ae (ae_of_all _ fun s => Finset.sum_mul _ _ _)
    _ = ∑ j ∈ Finset.range m, ∫ s : ℝ, F j s :=
      integral_finsetSum _ (fun j _ => hF j)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      have hEq : F j = (I j).indicator (fun s => b j * K s) := by
        funext s
        change (I j).indicator (fun _ => b j) s * K s =
          (I j).indicator (fun s => b j * K s) s
        by_cases hs : s ∈ I j
        · simp only [Set.indicator_of_mem hs]
        · simp only [Set.indicator_of_notMem hs, zero_mul]
      rw [hEq, integral_indicator measurableSet_Ico, integral_const_mul]
      change b j * (∫ s in Ico (β j) (β j+δ), Complex.exp ((-(s*t) : ℝ) * Complex.I)) = _
      rw [manuscript_boaskac_cell_fourier_affine (β j) δ t hδ]
      ac_rfl

end TuranConvex
