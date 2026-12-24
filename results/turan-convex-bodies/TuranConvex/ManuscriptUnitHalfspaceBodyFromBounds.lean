module
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

open Set Metric

namespace TuranConvex

/-- Geometry of the literal unit-normal half-space intersection, with
the same half-ball and radius-two bounds used in the comparison theorem.
No polynomial, Fourier, or support-supremum proof is loaded. -/
public theorem manuscript_unit_halfspace_body_from_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (h : E → ℝ) (hEven : ∀ x : E, h (-x) = h x)
    (hBounds : ∀ x : E, ‖x‖ = 1 → 1/2 ≤ h x ∧ h x ≤ 2) :
    let S := sphere (0:E) 1
    let K := {x : E | ∀ θ : S, inner ℝ x θ.val ≤ h θ.val}
    IsCompact K ∧ Convex ℝ K ∧ (∀ x ∈ K, -x ∈ K) ∧ (interior K).Nonempty ∧
      closedBall (0:E) (1/2) ⊆ K ∧ K ⊆ closedBall 0 2 := by
  intro S K
  have hn (θ : S) : ‖θ.val‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
  have hH (θ : S) : 1/2 ≤ h θ.val ∧ h θ.val ≤ 2 := hBounds θ.val (hn θ)
  have hEqK : K = ⋂ θ : S, {x : E | inner ℝ x θ.val ≤ h θ.val} := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iInter.mpr (fun θ => hx θ)
    · intro hx θ
      exact Set.mem_iInter.mp hx θ
  have hClosed : IsClosed (K) := by
    rw [hEqK]
    exact isClosed_iInter fun θ => isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hConvex : Convex ℝ K := by
    intro x hx y hy a b ha hb hab θ
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    calc
      _ ≤ a*h θ.val+b*h θ.val :=
        add_le_add (mul_le_mul_of_nonneg_left (hx θ) ha) (mul_le_mul_of_nonneg_left (hy θ) hb)
      _ = _ := by rw [←add_mul,hab,one_mul]
  have hLow : closedBall (0:E) (1/2) ⊆ K := by
    intro x hx θ
    have hx' : ‖x‖ ≤ 1/2 := by simpa only [mem_closedBall,dist_zero_right] using hx
    have hb := real_inner_le_norm x θ.val
    rw [hn θ,mul_one] at hb
    exact hb.trans (hx'.trans (hH θ).1)
  have hTop : K ⊆ closedBall 0 2 := by
    intro x hx
    by_cases hz : x = 0
    · rw [hz]
      exact mem_closedBall_self zero_le_two
    have hnz : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    let v : E := ‖x‖⁻¹ • x
    have hv : ‖v‖ = 1 := by
      change ‖‖x‖⁻¹ • x‖ = 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ hnz]
    let θ : S := ⟨v,mem_sphere_zero_iff_norm.mpr hv⟩
    have hc := hx θ
    have hId : inner ℝ x θ.val = ‖x‖ := by
      change inner ℝ x (‖x‖⁻¹ • x) = ‖x‖
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq,pow_two,←mul_assoc,inv_mul_cancel₀ hnz,one_mul]
    rw [hId] at hc
    simpa only [mem_closedBall,dist_zero_right] using hc.trans (hH θ).2
  have hSym : ∀ x ∈ K, -x ∈ K := by
    intro x hx θ
    let η : S := ⟨-θ.val,mem_sphere_zero_iff_norm.mpr (by simpa only [norm_neg] using hn θ)⟩
    have hi := hx η
    change inner ℝ x (-θ.val) ≤ h (-θ.val) at hi
    change inner ℝ (-x) θ.val ≤ h θ.val
    rw [inner_neg_right,hEven θ.val] at hi
    rwa [inner_neg_left]
  have hInt : (interior (K)).Nonempty := by
    have hh' : ball (0:E) (1/2) ⊆ interior (K) :=
      interior_maximal (ball_subset_closedBall.trans hLow) isOpen_ball
    exact ⟨0,hh' (mem_ball_self (half_pos zero_lt_one))⟩
  exact ⟨(isCompact_closedBall _ _).of_isClosed_subset hClosed hTop,
    hConvex,hSym,hInt,hLow,hTop⟩

end TuranConvex
