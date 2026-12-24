module

public import TuranConvex.ManuscriptStarHomogeneousChartABI
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith

namespace TuranConvex

/-- Coercive tangential derivative and positive support height force the
actual homogeneous star derivative to be invertible off the origin.
Its normal row is identified exactly without assuming determinant
positivity or any already supplied inverse. -/
public theorem manuscript_actual_star_derivative_bijective_from_tangent
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (X : E → E) (x : E) (hx : x ≠ 0) (L : E →L[ℝ] E) (H : ℝ) (hH : 0<H) :
    let u := ‖x‖⁻¹ • x
    inner ℝ u (X u)=H →
    (∀ v, inner ℝ u v=0 → inner ℝ u (L v)=0) →
    (∀ v, inner ℝ u v=0 → (1/2)*‖v‖^2≤ inner ℝ v (L v)) →
    let A := manuscriptStarHomogeneousDifferential X x L
    Function.Bijective A ∧ ∀ v : E, inner ℝ u (A v)=H*inner ℝ u v := by
  intro u hV hN hP A
  have hXu : ‖u‖=1 := by
    have hN₀ : 0<‖x‖ := norm_pos_iff.mpr hx
    change ‖‖x‖⁻¹ • x‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN₀),inv_mul_cancel₀ hN₀.ne']
  have hSelf : inner ℝ u u=1 := by rw [real_inner_self_eq_norm_sq,hXu,one_pow]
  have hRow (v : E) : inner ℝ u (A v)=H*inner ℝ u v := by
    have hTan : inner ℝ u (v-inner ℝ u v • u)=0 := by
      rw [inner_sub_right,real_inner_smul_right,hSelf,mul_one,sub_self]
    rw [show A v=L (v-inner ℝ u v • u)+inner ℝ u v • X u from
      manuscript_star_homogeneous_differential_apply X x L v,
      inner_add_right,real_inner_smul_right,hN _ hTan,hV,zero_add,mul_comm]
  have hZero (v : E) (hv : A v=0) : v=0 := by
    have hn := hRow v
    rw [hv,inner_zero_right] at hn
    have ht : inner ℝ u v=0 := (mul_eq_zero.mp hn.symm).resolve_left hH.ne'
    have hF : A v=L v := by
      rw [show A v=L (v-inner ℝ u v • u)+inner ℝ u v • X u from
        manuscript_star_homogeneous_differential_apply X x L v,ht,zero_smul,zero_smul,sub_zero,add_zero]
    have hCo := hP v ht
    rw [← hF,hv,inner_zero_right] at hCo
    have hs : ‖v‖^2=0 := le_antisymm (by linarith only [hCo]) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hs)
  have hInj : Function.Injective A.toLinearMap := by
    intro v w hvw
    apply sub_eq_zero.mp
    apply hZero (v-w)
    rw [map_sub,show A v=A w from hvw,sub_self]
  exact ⟨⟨hInj,LinearMap.injective_iff_surjective.mp hInj⟩,hRow⟩

end TuranConvex
