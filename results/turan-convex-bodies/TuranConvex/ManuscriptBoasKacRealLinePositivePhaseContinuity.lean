module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Exponential

open MeasureTheory Filter
open scoped Topology

namespace TuranConvex

public theorem manuscript_actual_real_line_positive_phase_continuous
    (W : ℝ → ℂ) (hW : Integrable W) :
    Continuous (fun s : ℝ => ∫ t : ℝ, W t * Complex.exp ((t*s : ℝ) * Complex.I)) := by
  let E (s t : ℝ) := Complex.exp ((t*s : ℝ) * Complex.I)
  have hT (s : ℝ) : Continuous (E s) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)
  have hS (t : ℝ) : Continuous (fun s : ℝ => E s t) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
  rw [continuous_iff_seqContinuous]
  intro u s hu
  exact tendsto_integral_of_dominated_convergence
    (F := fun n t => W t * E (u n) t) (f := fun t => W t * E s t)
    (fun t => ‖W t‖) (fun n => hW.aestronglyMeasurable.mul (hT (u n)).aestronglyMeasurable)
    hW.norm
    (fun n => ae_of_all _ fun t => by
      change ‖W t * Complex.exp ((t*(u n) : ℝ) * Complex.I)‖ ≤ ‖W t‖
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, le_rfl])
    (ae_of_all _ fun t => ((continuous_const.mul (hS t)).tendsto s).comp hu)

end TuranConvex
