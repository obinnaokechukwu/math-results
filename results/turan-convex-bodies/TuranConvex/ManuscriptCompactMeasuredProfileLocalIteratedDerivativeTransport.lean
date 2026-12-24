module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualCompactParameterIntegralIteratedHasDerivAt
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace TuranConvex

/-- Local-germ transport of a true compact measured iterated derivative.
The actual integrand, measure, and compact essential image are unchanged;
the equality on the parameter neighborhood identifies every ordinary
derivative of the physical profile, not just a totalized derivative. -/
public theorem manuscript_compact_measured_profile_local_iterated_derivative_transport
    {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (g : Y → E) (hg : Continuous g)
    (K₀ : Set E) (hK₀ : IsCompact K₀) (hAE : ∀ᵐ y ∂μ, g y∈K₀)
    (f : ℝ × E → F) (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (ψ : ℝ → F) (δ : ℝ)
    (hBulk : ∀ u : ℝ, |u|<δ → ψ u=∫ y, f (u,g y) ∂μ)
    (j : ℕ) (s : ℝ) (hs : |s|<δ) :
    HasDerivAt (iteratedDeriv j ψ) (iteratedDeriv (j+1) ψ s) s := by
  let Pf := fun u : ℝ => ∫ y, f (u,g y) ∂μ
  have habsCont : Tendsto (fun u : ℝ => |u|) (𝓝 s) (𝓝 |s|) :=
    (continuous_abs.continuousAt : ContinuousAt (fun u : ℝ => |u|) s).tendsto
  have hNear : ∀ᶠ u in 𝓝 s, |u|<δ :=
    habsCont.eventually (gt_mem_nhds hs)
  have hEq : ψ=ᶠ[𝓝 s] Pf :=
    hNear.mono fun u hu => hBulk u hu
  have hD := manuscript_actual_compact_parameter_integral_iterated_hasDerivAt
    μ g hg K₀ hK₀ hAE f hf j s
  rw [show iteratedDeriv (j+1) ψ s=
    iteratedDeriv (j+1) Pf s from (hEq.iteratedDeriv (j+1)).eq_of_nhds]
  exact hD.congr_of_eventuallyEq (hEq.iteratedDeriv j)

end TuranConvex
