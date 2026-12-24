module
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.Order.Compact
import TuranConvex.CompareShapeVariationOriginalSupportHalfspaces

open Set Metric

namespace TuranConvex

/-- Actual K near the ball: the literal unit-direction support
sandwich implies the two original ball inclusions for the same K.
This supplies the hypotheses of the indicator-defect energy identity. -/
public theorem manuscript_actual_support_sandwich_body_inclusions
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K) (hne : K.Nonempty) :
    let H := fun y : E => sSup ((fun z : E => inner ℝ z y) '' K)
    (∀ θ : E, ‖θ‖ = 1 → (1:ℝ)/2 ≤ H θ ∧ H θ ≤ 2) →
    closedBall (0:E) (1/2) ⊆ K ∧ K ⊆ closedBall (0:E) 2 := by
  intro H hBounds
  constructor
  · intro x hx
    apply (compareShapeVariation_mem_originalSupportHalfspaces K hK hne hc x).2
    intro θ hθ
    have hxn : ‖x‖ ≤ (1:ℝ)/2 := mem_closedBall_zero_iff.mp hx
    calc
      inner ℝ x θ ≤ ‖x‖*‖θ‖ := real_inner_le_norm _ _
      _ ≤ (1:ℝ)/2 := by rw [hθ,mul_one]; exact hxn
      _ ≤ H θ := (hBounds θ hθ).1
  · intro x hx
    by_cases hz : x = 0
    · subst x
      exact mem_closedBall_self zero_le_two
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hz
      let θ : E := ‖x‖⁻¹ • x
      have hθ : ‖θ‖ = 1 := by
        change ‖‖x‖⁻¹ • x‖ = 1
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
      have hdot : inner ℝ x θ ≤ H θ :=
        (compareShapeVariation_mem_originalSupportHalfspaces K hK hne hc x).1 hx θ hθ
      have heq : inner ℝ x θ = ‖x‖ := by
        change inner ℝ x (‖x‖⁻¹ • x) = _
        rw [real_inner_smul_right,real_inner_self_eq_norm_sq,pow_two,
          ←mul_assoc,inv_mul_cancel₀ hn.ne',one_mul]
      rw [heq] at hdot
      exact mem_closedBall_zero_iff.mpr (hdot.trans (hBounds θ hθ).2)

end TuranConvex
