module
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Compact
import TuranConvex.CompareShapeVariationOriginalSupportRegularity

open Set Metric

namespace TuranConvex

public theorem manuscript_actual_original_support_positive_homogeneous
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [Nontrivial E]
    (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hSym : ∀ x ∈ K, -x ∈ K) (hInterior : (interior K).Nonempty) :
    let H := fun y : E => sSup ((fun z : E => inner ℝ z y) '' K)
    Continuous H ∧ (∀ θ : sphere (0:E) 1, 0 < H θ.val) ∧
      ∀ (r : ℝ) (y : E), 0 ≤ r → H (r • y) = r * H y := by
  intro H
  have hne : K.Nonempty := hInterior.mono interior_subset
  have reg : Continuous H ∧ ∀ θ : E, ‖θ‖ = 1 → 0 < H θ :=
    compareShapeVariation_originalSupport_continuous_pos K hK hc hSym hInterior
  refine ⟨reg.1,fun θ => reg.2 _ (mem_sphere_zero_iff_norm.mp θ.property),?_⟩
  have hGreat (y : E) : IsGreatest ((fun z : E => inner ℝ z y) '' K) (H y) := by
    have hct : Continuous (fun z : E => inner ℝ z y) := continuous_id.inner continuous_const
    have hI := hK.image hct
    exact ⟨hI.sSup_mem (hne.image _), fun _ hz => le_csSup hI.bddAbove hz⟩
  intro r y hr
  have hct : Continuous (fun z : E => inner ℝ z (r • y)) :=
    continuous_id.inner continuous_const
  apply le_antisymm
  · apply csSup_le (hne.image _)
    rintro _ ⟨z,hz,rfl⟩
    change inner ℝ z (r • y) ≤ r * H y
    rw [real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left ((hGreat y).2 ⟨z,hz,rfl⟩) hr
  · obtain ⟨z,hz,hzH⟩ := (hGreat y).1
    rw [← hzH, ← real_inner_smul_right]
    exact le_csSup (hK.image hct).bddAbove ⟨z,hz,rfl⟩

end TuranConvex
