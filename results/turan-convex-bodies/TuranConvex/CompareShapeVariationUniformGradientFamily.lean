module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TuranConvex.CompareShapeVariationCompactGradient

public section

namespace TuranConvex

theorem compareShapeVariation_uniformSphereGradientFamily
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (Gs : ℝ → E → E) (G : E → E) (C : ℝ) (hC : 0 ≤ C)
    (hG : ContinuousOn G (Metric.sphere (0 : E) 1))
    (hconv : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ Metric.sphere (0 : E) 1, ‖Gs s x-G x‖ < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      (∀ x ∈ Metric.sphere (0 : E) 1, ‖Gs s x‖ ≤ M) ∧
      (∀ x ∈ Metric.sphere (0 : E) 1, ∀ y ∈ Metric.sphere (0 : E) 1,
        ‖x-y‖ ≤ C * |s| → ‖Gs s x-Gs s y‖ < 3*ε) := by
  obtain ⟨⟨M, hM0, hM⟩, hmod⟩ :=
    compareShapeVariation_unitSphereGradient_compactControls G hG
  refine ⟨M+1, by linarith, ?_⟩
  intro ε hε
  obtain ⟨a, ha, hclose⟩ := hconv ε hε
  obtain ⟨b, hb, hbounded⟩ := hconv 1 zero_lt_one
  obtain ⟨r, hr, hosc⟩ := hmod ε hε
  have hden : 0 < C+1 := by linarith
  refine ⟨min a (min b (r/(C+1))), lt_min ha (lt_min hb (div_pos hr hden)), ?_⟩
  intro s hs hsmall
  have hsa := hsmall.trans_le (min_le_left _ _)
  have hsb := (hsmall.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hsrad := (hsmall.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hsrad' := (lt_div_iff₀ hden).mp hsrad
  constructor
  · intro x hx
    have hh := dist_triangle (Gs s x) (G x) 0
    simp only [dist_eq_norm, sub_zero] at hh
    linarith [hbounded s hs hsb x hx, hM x hx]
  · intro x hx y hy hxy
    have hnear : ‖x-y‖ < r := by
      have hm : C * |s| ≤ |s| * (C+1) := by
        nlinarith only [abs_nonneg s, show |s| * (C+1) = C * |s| + |s| by ring]
      exact (hxy.trans hm).trans_lt hsrad'
    have hxclose := hclose s hs hsa x hx
    have hyclose := hclose s hs hsa y hy
    have hmid := hosc x hx y hy hnear
    have hh : dist (Gs s x) (Gs s y) ≤
        dist (Gs s x) (G x) + (dist (G x) (G y) + dist (G y) (Gs s y)) := by
      calc
        _ ≤ dist (Gs s x) (G x) + dist (G x) (Gs s y) := dist_triangle _ _ _
        _ ≤ _ := add_le_add (le_refl _) (dist_triangle _ _ _)
    rw [dist_comm (G y) (Gs s y)] at hh
    simp only [dist_eq_norm] at hh
    linarith only [hh, hxclose, hyclose, hmid]

end TuranConvex
