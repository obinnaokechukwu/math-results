module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

open Set
namespace TuranConvex

/-- A literal intrinsic C² norm convention for the original support
difference: the supremum of its absolute values, gradient norms and
unit-tangent covariant Hessian norms, together with zero. This is
the maximum of the three usual sup norms and supplies the precise
positive scale used in the near-ellipsoid theorem. -/
public theorem manuscript_actual_intrinsic_C2_max_norm_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (G : E → E)
    (A : ∀ x : E, LinearMap.ker ((innerSL ℝ x).toLinearMap) →L[ℝ] E) :
    let h := fun x : E => sSup ((fun z : E => inner ℝ z x) '' K)
    let Q := fun (x : E) (z : LinearMap.ker ((innerSL ℝ x).toLinearMap)) =>
      A x z-inner ℝ x (A x z) • x
    let R : Set ℝ := {r |
      r=0 ∨
      (∃ x : E, ‖x‖=1 ∧ r=|h x-1|) ∨
      (∃ x : E, ‖x‖=1 ∧ r=‖G x‖) ∨
      (∃ x : E, ‖x‖=1 ∧ ∃ z : LinearMap.ker ((innerSL ℝ x).toLinearMap),
        ‖z‖≤1 ∧ r=‖Q x z‖)}
    let s := sSup R
    BddAbove R →
    0 ≤ s ∧
    (∀ x : E, ‖x‖=1 → |h x-1| ≤ s) ∧
    (∀ x : E, ‖x‖=1 → ‖G x‖ ≤ s) ∧
    ∀ x : E, ‖x‖=1 → ∀ z : LinearMap.ker ((innerSL ℝ x).toLinearMap),
      ‖Q x z‖ ≤ s*‖z‖ := by
  intro h Q R s hB
  have hs : 0 ≤ s := le_csSup hB (Or.inl rfl)
  refine ⟨hs,?_,?_,?_⟩
  · intro x hx
    exact le_csSup hB (Or.inr (Or.inl ⟨x,hx,rfl⟩))
  · intro x hx
    exact le_csSup hB (Or.inr (Or.inr (Or.inl ⟨x,hx,rfl⟩)))
  · intro x hx z
    by_cases hz : z=0
    · rw [hz]
      simp only [Q,map_zero,inner_zero_right,zero_smul,sub_zero,norm_zero,mul_zero]
      exact le_rfl
    · have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let z' := ‖z‖⁻¹ • z
      have hz' : ‖z'‖ = 1 := by
        change ‖‖z‖⁻¹ • z‖ = 1
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
      have hb : ‖Q x z'‖ ≤ s := le_csSup hB
        (Or.inr (Or.inr (Or.inr ⟨x,hx,z',hz'.le,rfl⟩)))
      have hQ : Q x z' = ‖z‖⁻¹ • Q x z := by
        change A x (‖z‖⁻¹ • z)-inner ℝ x (A x (‖z‖⁻¹ • z)) • x =
          ‖z‖⁻¹ • (A x z-inner ℝ x (A x z) • x)
        rw [map_smul,real_inner_smul_right,smul_sub,smul_smul]
      rw [hQ,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),←div_eq_inv_mul] at hb
      exact (div_le_iff₀ hp).mp hb

end TuranConvex
