module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Order.Compact

public section

open Set

namespace TuranConvex

/-- The original compact convex body is exactly the intersection of
its support halfspaces over unit normals. The support expression is
the literal supremum in the project's `convexBodySupport` definition. -/
theorem compareShapeVariation_mem_originalSupportHalfspaces
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (hK : IsCompact K) (hne : K.Nonempty) (hc : Convex ℝ K) (x : E) :
    x ∈ K ↔ ∀ ω : E, ‖ω‖ = 1 →
      inner ℝ x ω ≤ sSup ((fun z : E => inner ℝ z ω) '' K) := by
  constructor
  · intro hx ω _
    have hct : Continuous (fun z : E => inner ℝ z ω) :=
      continuous_id.inner continuous_const
    exact le_csSup (hK.image hct).bddAbove ⟨x, hx, rfl⟩
  · intro h
    by_contra hx
    obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
      hne hK.isComplete hc x
    let y : E := x - v
    have hy0 : y ≠ 0 := sub_ne_zero.mpr (fun he => hx (he.symm ▸ hv))
    have hyNorm : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hUpper (z : E) (hz : z ∈ K) : inner ℝ z y ≤ inner ℝ v y := by
      have hz' : inner ℝ y (z - v) ≤ 0 :=
        (norm_eq_iInf_iff_real_inner_le_zero hc hv).mp hmin z hz
      rw [← real_inner_comm y (z - v), inner_sub_left] at hz'
      exact sub_nonpos.mp hz'
    have hxStrict : inner ℝ v y < inner ℝ x y := by
      apply sub_pos.mp
      rw [← inner_sub_left]
      change 0 < inner ℝ y y
      rw [real_inner_self_eq_norm_sq]
      exact pow_pos hyNorm 2
    let ω : E := ‖y‖⁻¹ • y
    have hω : ‖ω‖ = 1 := by
      change ‖‖y‖⁻¹ • y‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hyNorm),
        inv_mul_cancel₀ hyNorm.ne']
    have hTo (z : E) : inner ℝ z ω = ‖y‖⁻¹ * inner ℝ z y := by
      change inner ℝ z (‖y‖⁻¹ • y) = _
      exact real_inner_smul_right z y ‖y‖⁻¹
    have hb : sSup ((fun z : E => inner ℝ z ω) '' K) ≤
        ‖y‖⁻¹ * inner ℝ v y := by
      apply csSup_le (hne.image _)
      rintro _ ⟨z, hz, rfl⟩
      change inner ℝ z ω ≤ ‖y‖⁻¹ * inner ℝ v y
      rw [hTo]
      exact mul_le_mul_of_nonneg_left (hUpper z hz) (inv_nonneg.mpr hyNorm.le)
    have hxUpper := (h ω hω).trans hb
    have hxLower : ‖y‖⁻¹ * inner ℝ v y < inner ℝ x ω := by
      rw [hTo]
      exact mul_lt_mul_of_pos_left hxStrict (inv_pos.mpr hyNorm)
    exact (not_lt_of_ge hxUpper) hxLower

end TuranConvex
