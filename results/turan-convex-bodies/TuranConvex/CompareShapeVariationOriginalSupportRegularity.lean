module

public import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

public section

open Set

namespace TuranConvex

/-- Continuity of the exact support supremum and positivity in every
unit direction for the original origin-symmetric full-dimensional body. -/
theorem compareShapeVariation_originalSupport_continuous_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hSym : ∀ z ∈ K, -z ∈ K) (hInterior : (interior K).Nonempty) :
    let H := fun y : E => sSup ((fun z : E => inner ℝ z y) '' K)
    Continuous H ∧ ∀ θ : E, ‖θ‖ = 1 → 0 < H θ := by
  let H := fun y : E => sSup ((fun z : E => inner ℝ z y) '' K)
  obtain ⟨x, hx⟩ := hInterior
  have hne : K.Nonempty := ⟨x, interior_subset hx⟩
  have hSupport (y : E) : IsGreatest ((fun z : E => inner ℝ z y) '' K) (H y) := by
    have hct : Continuous (fun z : E => inner ℝ z y) :=
      continuous_id.inner continuous_const
    have hi := hK.image hct
    exact ⟨hi.sSup_mem (hne.image _), fun t ht => le_csSup hi.bddAbove ht⟩
  have hBelow (y z : E) (hz : z ∈ K) : inner ℝ z y ≤ H y :=
    (hSupport y).2 ⟨z, hz, rfl⟩
  obtain ⟨R, hRpos, hR⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : E)
  have hbound (y z : E) : H y - H z ≤ R * ‖y-z‖ := by
    obtain ⟨u, hu, hEq⟩ := (hSupport y).1
    have hNu : ‖u‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hu
    calc
      H y - H z ≤ inner ℝ u y - inner ℝ u z := by
        rw [← hEq]
        exact sub_le_sub_left (hBelow z u hu) _
      _ = inner ℝ u (y-z) := (inner_sub_right u y z).symm
      _ ≤ ‖u‖ * ‖y-z‖ := real_inner_le_norm _ _
      _ ≤ R * ‖y-z‖ := mul_le_mul_of_nonneg_right hNu (norm_nonneg _)
  change Continuous H ∧ ∀ θ : E, ‖θ‖ = 1 → 0 < H θ
  constructor
  · have hLip : LipschitzWith (Real.toNNReal R) H := by
      apply LipschitzWith.of_dist_le_mul
      intro y z
      rw [Real.dist_eq, Real.coe_toNNReal _ hRpos.le, dist_eq_norm]
      apply abs_le.mpr
      refine ⟨?_, hbound y z⟩
      have hz := hbound z y
      rw [norm_sub_rev z y] at hz
      linarith
    exact hLip.continuous
  · intro θ hθ
    let P := (fun z : E => -z) ⁻¹' interior K
    have ho : IsOpen P := isOpen_interior.preimage continuous_neg
    have hPK : P ⊆ K := by
      intro z hz
      have hNeg : -z ∈ interior K := hz
      have hBack := hSym (-z) (interior_subset hNeg)
      simpa only [neg_neg] using hBack
    have hin : -x ∈ interior K := by
      apply interior_maximal hPK ho
      change - -x ∈ interior K
      simpa only [neg_neg] using hx
    have h0 : (0 : E) ∈ interior K := by
      simpa only [midpoint_self_neg] using hc.interior.midpoint_mem hx hin
    obtain ⟨a, ha, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    have ht : (a/2) • θ ∈ K := by
      apply hBall
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos ha), hθ, mul_one]
      linarith
    have hh := hBelow θ ((a/2) • θ) ht
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hθ, one_pow, mul_one] at hh
    exact (half_pos ha).trans_le hh

end TuranConvex
