module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory Metric Set
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_actual_closed_unit_ball_PSD_window_data (d : ℕ) :
    let E := EuclideanSpace ℝ (Fin d)
    let ρ := (closedBall (0 : E) 1).indicator (fun _ : E => (1 : ℝ))
    Measurable ρ ∧ Integrable ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (0 < ∫ x, ρ x) ∧
      MemLp (fun x => (ρ x : ℂ)) 2 volume ∧ (0 < ∫ x, ‖(ρ x : ℂ)‖^2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let B := closedBall (0 : E) 1
  let ρ := B.indicator (fun _ : E => (1 : ℝ))
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hBm := hBc.measurableSet
  have hBt : μ B < ∞ := hBc.measure_lt_top
  have hb : 0 < μ.real B := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0 : E) zero_lt_one).ne' hBt.ne
  have hρM : Measurable ρ := measurable_const.indicator hBm
  have hρI : Integrable ρ := (integrable_indicator_iff hBm).2 (integrableOn_const hBt.ne)
  have hρ0 (x : E) : 0 ≤ ρ x := by
    by_cases hx : x ∈ B
    · simpa only [ρ,indicator_of_mem hx] using (zero_le_one : (0:ℝ) ≤ 1)
    · simp only [ρ,indicator_of_notMem hx,le_refl]
  have hMass : 0 < ∫ x, ρ x := by
    change 0 < ∫ x : E, B.indicator (fun _ : E => (1 : ℝ)) x
    rw [integral_indicator hBm,setIntegral_const,smul_eq_mul,mul_one]
    exact hb
  have hEq : (fun x : E => (ρ x : ℂ)) = B.indicator (fun _ : E => (1 : ℂ)) := by
    funext x
    by_cases hx : x ∈ B
    · simp only [ρ,indicator_of_mem hx,Complex.ofReal_one]
    · simp only [ρ,indicator_of_notMem hx,Complex.ofReal_zero]
  have hρ₂ : MemLp (fun x : E => (ρ x : ℂ)) 2 μ := by
    rw [hEq]
    exact memLp_indicator_const 2 hBm.nullMeasurableSet (1 : ℂ) (.inr hBt.ne)
  have hEq2 : (fun x : E => ‖(ρ x : ℂ)‖^2) = ρ := by
    funext x
    by_cases hx : x ∈ B
    · simp only [ρ,indicator_of_mem hx,Complex.norm_real,Real.norm_eq_abs,abs_one,one_pow]
    · simp only [ρ,indicator_of_notMem hx,Complex.norm_real,Real.norm_eq_abs,abs_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hEnergy : 0 < ∫ x : E, ‖(ρ x : ℂ)‖^2 := by rw [hEq2]; exact hMass
  exact ⟨hρM,hρI,hρ0,hMass,hρ₂,hEnergy⟩

end TuranConvex
