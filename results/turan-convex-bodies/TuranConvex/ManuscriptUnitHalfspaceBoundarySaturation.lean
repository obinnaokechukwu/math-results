module
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

open Set Metric

namespace TuranConvex

/-- In the literal unit-normal halfspace intersection, a point of the
body is on its boundary exactly when one actual directional constraint
is saturated. The forward direction takes a positive minimum gap on
the compact sphere, not an assumed supporting-hyperplane theorem. -/
public theorem manuscript_unit_halfspace_boundary_saturation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (h : E → ℝ) (hCont : ContinuousOn h (sphere (0:E) 1))
    (e : E) (he : ‖e‖ = 1) :
    let S := sphere (0:E) 1
    let K := {x : E | ∀ θ : S, inner ℝ x θ.val ≤ h θ.val}
    ∀ z ∈ K, z ∈ frontier K ↔ ∃ θ : S, inner ℝ z θ.val = h θ.val := by
  intro S K z hz
  constructor
  · intro hb
    have hNot : z ∉ interior K := hb.2
    by_contra hFail
    let gap := fun x : E => h x-inner ℝ z x
    have hg : ContinuousOn gap S :=
      hCont.sub (continuous_const.inner continuous_id).continuousOn
    have hne : S.Nonempty := ⟨e,mem_sphere_zero_iff_norm.mpr he⟩
    obtain ⟨w,hw,hmin⟩ := (isCompact_sphere (0:E) 1).exists_isMinOn hne hg
    let δ := gap w
    have hδ : 0 < δ := by
      change 0 < h w-inner ℝ z w
      apply sub_pos.mpr
      exact lt_of_le_of_ne (hz ⟨w,hw⟩) (fun hc => hFail ⟨⟨w,hw⟩,hc⟩)
    have hBall : ball z δ ⊆ K := by
      intro y hy θ
      have hθ : ‖θ.val‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
      have hy' : ‖y-z‖ < δ := by
        simpa only [mem_ball,dist_eq_norm] using hy
      have hB : inner ℝ y θ.val-inner ℝ z θ.val ≤ δ := by
        rw [←inner_sub_left]
        have hp := real_inner_le_norm (y-z) θ.val
        rw [hθ,mul_one] at hp
        exact hp.trans hy'.le
      change inner ℝ y θ.val ≤ h θ.val
      exact (sub_le_sub_iff_right _).mp (hB.trans (hmin θ.property))
    exact hNot (mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨δ,hδ,hBall⟩))
  · rintro ⟨θ,hθ⟩
    refine ⟨subset_closure hz,?_⟩
    intro hZ
    obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hZ)
    have hθn : ‖θ.val‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
    have hInside : z+(ε/2) • θ.val ∈ ball z ε := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        abs_of_pos (half_pos hε),hθn,mul_one]
      exact half_lt_self hε
    have hSat := (hBall hInside) θ
    change inner ℝ (z+(ε/2) • θ.val) θ.val ≤ h θ.val at hSat
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hθn,one_pow,mul_one,hθ] at hSat
    exact (not_le_of_gt (lt_add_of_pos_right _ (half_pos hε))) hSat

end TuranConvex
