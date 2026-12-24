module
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Filter Set Metric
open scoped Topology

namespace TuranConvex

/-- A uniform punctured-neighborhood estimate gives an actual scalar modulus
that dominates all deviations eventually and tends to zero. -/
public theorem uniform_null_modulus_of_all_fields
    {S : Type*} [Nonempty S] (f : ℝ → S → ℝ) (g : S → ℝ)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ θ : S, |f s θ-g θ| ≤ ε) :
    ∃ α : ℝ → ℝ, Tendsto α (𝓝[≠] (0:ℝ)) (𝓝 0) ∧
      ∀ᶠ s in (𝓝[≠] (0:ℝ)), ∀ θ : S, |f s θ-g θ| ≤ α s := by
  classical
  let α (s : ℝ) : ℝ := sSup (Set.range fun θ : S => |f s θ-g θ|)
  let θ₀ : S := Classical.choice inferInstance
  have hSup (s R : ℝ) (hR : ∀ θ:S, |f s θ-g θ| ≤ R) :
      (∀ θ:S, |f s θ-g θ| ≤ α s) ∧ 0 ≤ α s ∧ α s ≤ R := by
    have hBd : BddAbove (Set.range fun θ:S => |f s θ-g θ|) := ⟨R,by
      rintro _ ⟨θ,rfl⟩
      exact hR θ⟩
    have hLow (θ:S) : |f s θ-g θ| ≤ α s := le_csSup hBd ⟨θ,rfl⟩
    refine ⟨hLow,(abs_nonneg _).trans (hLow θ₀), csSup_le ⟨_,θ₀,rfl⟩ ?_⟩
    rintro _ ⟨θ,rfl⟩
    exact hR θ
  refine ⟨α,?_,?_⟩
  · apply Metric.tendsto_nhdsWithin_nhds.2
    intro ε hε
    obtain ⟨δ,hδ,hδu⟩ := h (ε/2) (half_pos hε)
    refine ⟨δ,hδ,?_⟩
    intro s hs hsδ
    rw [Real.dist_eq,sub_zero] at hsδ
    rw [Real.dist_eq,sub_zero]
    obtain ⟨_,hAn,hAb⟩ := hSup s (ε/2) (hδu s hs hsδ)
    rw [abs_of_nonneg hAn]
    exact hAb.trans_lt (half_lt_self hε)
  · obtain ⟨δ,hδ,hδu⟩ := h 1 zero_lt_one
    have hNear₀ : ∀ᶠ s : ℝ in (𝓝 (0:ℝ)), |s| < δ := by
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with s hs
      have hdist : dist s 0 < δ := hs
      simpa only [Real.dist_eq,sub_zero] using hdist
    have hNear : ∀ᶠ s : ℝ in (𝓝[≠] (0:ℝ)), |s| < δ :=
      eventually_nhdsWithin_of_eventually_nhds hNear₀
    filter_upwards [hNear,self_mem_nhdsWithin] with s hsδ hs
    exact (hSup s 1 (hδu s hs hsδ)).1

end TuranConvex
