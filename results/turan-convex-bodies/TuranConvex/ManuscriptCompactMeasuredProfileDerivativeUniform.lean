module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualCompactParameterIntegralIteratedDeriv
import TuranConvex.ManuscriptIteratedRealParamPartialJoint
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Set Filter Metric MeasureTheory
open scoped Topology
namespace TuranConvex

/-- A uniform bound for the literal derivatives of profiles identified
on one signed interval with integrals of a fixed jointly smooth kernel.
No compactness of the integration type or the index type is required:
the same finite measure has one compact essential image for every index.
The identity is used on actual parameter germs. -/
public theorem manuscript_compact_measured_profile_derivative_uniform
    {I E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ]
    (f : ℝ × E → F) (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (K₀ : Set E) (hK₀ : IsCompact K₀)
    (g : I → Y → E) (hg : ∀ i, Continuous (g i))
    (hAE : ∀ i, ∀ᵐ y ∂μ, g i y ∈ K₀)
    (δ : ℝ) (_hδ : 0<δ) (ψ : ℝ → I → F)
    (hEq : ∀ s : ℝ, |s|<δ → ∀ i, ψ s i=∫ y, f (s,g i y) ∂μ) :
    ∀ j : ℕ, ∃ C≥0, ∀ i : I,
      ContinuousOn (iteratedDeriv j (fun s => ψ s i)) (Ioo (-δ) δ) ∧
      ∀ s : ℝ, |s|<δ → ‖iteratedDeriv j (fun u => ψ u i) s‖≤C := by
  intro j
  obtain ⟨J,hJ,hJet⟩ := manuscript_iterated_real_param_partial_joint f hf j
  have hK₁ : IsCompact (Icc (-δ) δ ×ˢ K₀) := isCompact_Icc.prod hK₀
  obtain ⟨B,hB⟩ := hK₁.exists_bound_of_continuousOn (hJ 0).continuous.continuousOn
  let B₀ := max B 0
  let C := μ.real univ*B₀
  refine ⟨C,mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _),?_⟩
  intro i
  let P := fun s : ℝ => ∫ y, f (s,g i y) ∂μ
  have hD := manuscript_actual_compact_parameter_integral_iterated_deriv
    μ (g i) (hg i) K₀ hK₀ (hAE i) f hf j
  have hE (s : ℝ) (hs : |s|<δ) :
      iteratedDeriv j (fun u => ψ u i) s=iteratedDeriv j P s := by
    have hcont : Tendsto (fun u : ℝ => |u|) (𝓝 s) (𝓝 |s|) :=
      (continuous_abs.continuousAt : ContinuousAt (fun u : ℝ => |u|) s).tendsto
    have hu : ∀ᶠ u in 𝓝 s, |u|<δ := hcont.eventually (gt_mem_nhds hs)
    have hh : (fun u => ψ u i) =ᶠ[𝓝 s] P := hu.mono (fun u hu₀ => hEq u hu₀ i)
    exact (hh.iteratedDeriv j).eq_of_nhds
  refine ⟨hD.2.1.continuousOn.congr (fun s hs => hE s (abs_lt.mpr hs)),?_⟩
  intro s hs
  rw [hE s hs,show iteratedDeriv j P s=
    ∫ y, iteratedDeriv j (fun u : ℝ => f (u,g i y)) s ∂μ from hD.1 s]
  have hNorm : ∀ᵐ y ∂μ, ‖iteratedDeriv j (fun u : ℝ => f (u,g i y)) s‖≤B₀ := by
    filter_upwards [hAE i] with y hy
    rw [hJet]
    exact (hB (s,g i y) ⟨(abs_le.mp hs.le),hy⟩).trans (le_max_left _ _)
  exact (norm_integral_le_of_norm_le (integrable_const B₀) hNorm).trans_eq
    (by rw [integral_const,smul_eq_mul])

end TuranConvex
