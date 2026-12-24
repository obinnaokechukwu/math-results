module
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.Basic

open Metric Set

namespace TuranConvex

/-- The original Euclidean unit ball has unit gauge radius and literal
support one in every unit direction. Support is genuinely attained at θ. -/
public theorem manuscript_unit_ball_literal_support_and_radius
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ : sphere (0:E) 1) :
    let B := closedBall (0:E) 1
    (gauge B (θ:E))⁻¹ = 1 ∧
      sSup ((fun x : E => inner ℝ (θ:E) x) '' B) = 1 := by
  intro B
  have hθ : ‖(θ:E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
  constructor
  · change (gauge (closedBall (0:E) 1) (θ:E))⁻¹ = 1
    rw [gauge_closedBall zero_le_one, hθ, div_one, inv_one]
  · apply IsGreatest.csSup_eq
    constructor
    · refine ⟨(θ:E),mem_closedBall_zero_iff.mpr hθ.le,?_⟩
      change inner ℝ (θ:E) (θ:E) = 1
      rw [real_inner_self_eq_norm_sq,hθ,one_pow]
    · rintro _ ⟨x,hx,rfl⟩
      have hx' : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
      have hi : |inner ℝ (θ:E) x| ≤ ‖x‖ := by
        simpa only [hθ,one_mul] using abs_real_inner_le_norm (θ:E) x
      exact (le_abs_self _).trans (hi.trans hx')

end TuranConvex
