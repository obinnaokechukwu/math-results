module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Topology.MetricSpace.ProperSpace
import TuranConvex.ManuscriptUnitHalfspaceBoundarySaturation
import TuranConvex.ManuscriptQuadraticSupportGapUniqueness
import Mathlib.Tactic.Linarith

open Set Metric
namespace TuranConvex

/-- The lower and upper quadratic normal gaps of one literal support map
identify exactly its boundary points, with no supplied chart or
surjectivity. Applied to the actual finite support family this gives the
same-body Gauss normal map needed for the star chart. -/
public theorem manuscript_actual_gauss_frontier_from_quadratic_gaps
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (e : E) (he : ‖e‖ = 1) (h : E → ℝ) (X : E → E)
    (hCont : ContinuousOn h (sphere (0:E) 1)) (c C : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C)
    (hSat : ∀ w : sphere (0:E) 1, inner ℝ (X w.val) w.val = h w.val)
    (hGap : ∀ θ w : sphere (0:E) 1,
      c*(1-inner ℝ θ.val w.val) ≤ h θ.val-inner ℝ (X w.val) θ.val ∧
      h θ.val-inner ℝ (X w.val) θ.val ≤ C*(1-inner ℝ θ.val w.val)) :
    let S := sphere (0:E) 1
    let K := {z : E | ∀ θ : S, inner ℝ z θ.val ≤ h θ.val}
    (∀ z ∈ K, ∀ w : S, inner ℝ z w.val = h w.val → z = X w.val) ∧
      Set.range (fun w : S => X w.val) = frontier K ∧
      Set.BijOn X S (frontier K) := by
  intro S K
  have hn (w : S) : ‖w.val‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
  have hLower (θ w : S) : 0 ≤ 1-inner ℝ θ.val w.val := by
    apply sub_nonneg.mpr
    simpa only [hn θ,hn w,mul_one] using real_inner_le_norm θ.val w.val
  have hX (w : S) : X w.val ∈ K := by
    intro θ
    exact sub_nonneg.mp ((mul_nonneg hc.le (hLower θ w)).trans (hGap θ w).1)
  have hK : IsClosed K := by
    have hm : K = ⋂ θ : S, {z : E | inner ℝ z θ.val ≤ h θ.val} := by
      ext z
      constructor
      · intro hz
        exact mem_iInter.mpr (fun θ => hz θ)
      · intro hz θ
        exact mem_iInter.mp hz θ
    rw [hm]
    exact isClosed_iInter (fun θ => isClosed_le (continuous_id.inner continuous_const) continuous_const)
  have hUnique (z : E) (hz : z ∈ K) (w : S)
      (hzw : inner ℝ z w.val = h w.val) : z = X w.val := by
    let u := z-X w.val
    have hu : inner ℝ u w.val = 0 := by
      change inner ℝ (z-X w.val) w.val = 0
      rw [inner_sub_left,hzw,hSat w,sub_self]
    have hUz : u = 0 :=
      manuscript_quadratic_support_gap_uniqueness w.val u (hn w) hu C hC (fun θ hθ => by
        let v : S := ⟨θ,mem_sphere_zero_iff_norm.mpr hθ⟩
        change inner ℝ (z-X w.val) θ ≤ C*(1-inner ℝ w.val θ)
        rw [inner_sub_left]
        calc
          _ ≤ h v.val-inner ℝ (X w.val) v.val := sub_le_sub_right (hz v) _
          _ ≤ C*(1-inner ℝ v.val w.val) := (hGap v w).2
          _ = _ := congrArg (fun r : ℝ => C*(1-r)) (real_inner_comm w.val θ))
    exact sub_eq_zero.mp hUz
  have hRange : Set.range (fun w : S => X w.val) = frontier K := by
    apply Set.ext
    intro z
    constructor
    · rintro ⟨w,rfl⟩
      exact (manuscript_unit_halfspace_boundary_saturation h hCont e he
        (X w.val) (hX w)).2 ⟨w,hSat w⟩
    · intro hz
      have hzK : z ∈ K := by
        rw [← hK.closure_eq]
        exact frontier_subset_closure hz
      obtain ⟨w,hw⟩ := (manuscript_unit_halfspace_boundary_saturation h hCont e he z hzK).1 hz
      exact ⟨w,(hUnique z hzK w hw).symm⟩
  refine ⟨hUnique,hRange,?_,?_,?_⟩
  · intro x hx
    rw [← hRange]
    exact ⟨⟨x,hx⟩,rfl⟩
  · intro x hx y hy hxy
    let x' : S := ⟨x,hx⟩
    let y' : S := ⟨y,hy⟩
    have hl := (hGap x' y').1
    change c*(1-inner ℝ x y) ≤ h x-inner ℝ (X y) x at hl
    have hsx : inner ℝ (X x) x = h x := hSat x'
    rw [← hxy,hsx,sub_self] at hl
    have hi : 1-inner ℝ x y ≤ 0 :=
      le_of_not_gt (fun hp => (not_lt_of_ge hl) (mul_pos hc hp))
    have hj : 0 ≤ 1-inner ℝ x y := hLower x' y'
    have hNorm : ‖x-y‖^2 = 0 := by
      rw [norm_sub_sq_real,show ‖x‖ = 1 from hn x',show ‖y‖ = 1 from hn y']
      linarith only [hi,hj]
    have hMul : ‖x-y‖*‖x-y‖=0 := by simpa only [pow_two] using hNorm
    have hZ : ‖x-y‖=0 := (mul_eq_zero.mp hMul).elim id id
    exact sub_eq_zero.mp (norm_eq_zero.mp hZ)
  · intro z hz
    rw [← hRange] at hz
    obtain ⟨w,hw⟩ := hz
    exact ⟨w.val,w.property,hw⟩

end TuranConvex
