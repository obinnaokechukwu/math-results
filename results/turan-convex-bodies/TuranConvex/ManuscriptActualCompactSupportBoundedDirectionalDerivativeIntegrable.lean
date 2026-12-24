module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

open Set Metric MeasureTheory
namespace TuranConvex

/-- The actual directional derivative of a compactly supported function is
integrable when its norm is bounded. The proof uses the actual measurable
Fréchet derivative and compact support, not derivative continuity. -/
public theorem manuscript_actual_compact_support_bounded_directional_derivative_integrable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (F : E → ℂ) (θ : E) (hFC : HasCompactSupport F)
    (M : ℝ) (hNorm : ∀ y : E, ‖fderiv ℝ F y θ‖ ≤ M) :
    Integrable (fun y : E => fderiv ℝ F y θ) (volume : Measure E) := by
  have hSc : HasCompactSupport (fun y : E => fderiv ℝ F y θ) := HasCompactSupport.fderiv_apply ℝ hFC θ
  have hMe : AEStronglyMeasurable (fun y : E => fderiv ℝ F y θ) volume :=
    (measurable_fderiv_apply_const ℝ F θ).aestronglyMeasurable
  exact memLp_one_iff_integrable.1 (hSc.memLp_of_bound hMe M (ae_of_all _ hNorm))

end TuranConvex
