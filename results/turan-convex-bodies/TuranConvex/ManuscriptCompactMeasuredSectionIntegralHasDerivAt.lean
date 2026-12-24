module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith

open Filter Set Metric MeasureTheory
open scoped Topology
namespace TuranConvex

/-- One genuine derivative through a measured compact essential range.
The source measure is the same finite measure, and the continuous
candidate derivative is an actual pointwise HasDerivAt, not a totalized
derivative inferred from continuity. No compact source type is assumed. -/
public theorem manuscript_compact_measured_section_integral_hasDerivAt
    {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (g : Y → E) (hg : Continuous g)
    (K₀ : Set E) (hK₀ : IsCompact K₀) (hAE : ∀ᵐ y ∂μ, g y∈K₀)
    (J J' : ℝ × E → F) (hJ : Continuous J) (hJ' : Continuous J')
    (hPoint : ∀ (u : ℝ) (y : Y),
      HasDerivAt (fun v : ℝ => J (v,g y)) (J' (u,g y)) u)
    (s : ℝ) (hI : Integrable (fun y => J (s,g y)) μ) :
    HasDerivAt (fun u : ℝ => ∫ y, J (u,g y) ∂μ)
      (∫ y, J' (s,g y) ∂μ) s := by
  let L := Icc (s-1) (s+1)
  have hL : L∈𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hK : IsCompact (L ×ˢ K₀) := isCompact_Icc.prod hK₀
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hJ'.continuousOn
  have hSmGen (G : E→F) (hG : Continuous G) :
      AEStronglyMeasurable (fun y => G (g y)) μ := by
    let _ : MeasurableSpace F := borel F
    let _ : BorelSpace F := ⟨rfl⟩
    refine aestronglyMeasurable_iff_aemeasurable_separable.mpr
      ⟨(hG.comp hg).measurable.aemeasurable, G '' K₀, (hK₀.image hG).isSeparable, ?_⟩
    exact hAE.mono (fun y hy => ⟨g y, hy, rfl⟩)
  have hSm (u : ℝ) : AEStronglyMeasurable (fun y => J (u,g y)) μ :=
    hSmGen (fun z : E => J (u,z)) (hJ.comp (continuous_const.prodMk continuous_id))
  have hSm' : AEStronglyMeasurable (fun y => J' (s,g y)) μ :=
    hSmGen (fun z : E => J' (s,z)) (hJ'.comp (continuous_const.prodMk continuous_id))
  have hEst : ∀ᵐ y ∂μ, ∀ u∈L, ‖J' (u,g y)‖≤B :=
    hAE.mono (fun y hy u hu => hB (u,g y) ⟨hu,hy⟩)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hL
    (Filter.Eventually.of_forall hSm) hI hSm' hEst (integrable_const B)
    (Filter.Eventually.of_forall (fun y u _ => hPoint u y))).2

end TuranConvex
