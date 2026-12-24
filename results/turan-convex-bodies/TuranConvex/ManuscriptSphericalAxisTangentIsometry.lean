module
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Abel

namespace TuranConvex

/-- Exact axial and transverse coordinates relative to a given unit
direction. The chart is a real-linear isometry, not an unspecified
rotation, and returns the genuine dot-product height. -/
public theorem manuscript_spherical_axis_tangent_isometry
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (θ : E) (hθ : ‖θ‖ = 1) :
    let W := LinearMap.ker ((innerSL ℝ θ).toLinearMap)
    ∃ e : WithLp 2 (ℝ × W) ≃ₗᵢ[ℝ] E,
      (∀ (r : ℝ) (v : W), e (WithLp.toLp 2 (r,v)) = r • θ + (v:E)) ∧
      (∀ x : E, (e.symm x).fst = inner ℝ θ x ∧
        ((e.symm x).snd:E) = x - (inner ℝ θ x) • θ) := by
  intro W
  have hself : inner ℝ θ θ = 1 := by rw [real_inner_self_eq_norm_sq,hθ,one_pow]
  have hv (v : W) : inner ℝ θ (v:E) = 0 := v.property
  let g : E → WithLp 2 (ℝ × W) := fun x =>
    WithLp.toLp 2 (inner ℝ θ x,⟨x - (inner ℝ θ x) • θ,by
      change inner ℝ θ (x-(inner ℝ θ x) • θ) = 0
      simp only [inner_sub_right,real_inner_smul_right,hself,mul_one,sub_self]⟩)
  let f : WithLp 2 (ℝ × W) → E := fun x => x.fst • θ + (x.snd:E)
  have hi : Function.LeftInverse g f := by
    intro x
    have hF : inner ℝ θ (f x) = x.fst := by
      simp only [f,inner_add_right,real_inner_smul_right,hself,hv,mul_one,add_zero]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact hF
    · apply Subtype.ext
      change f x-(inner ℝ θ (f x)) • θ = (x.snd:E)
      rw [hF]
      exact add_sub_cancel_left _ _
  have hj : Function.RightInverse g f := by
    intro x
    change (inner ℝ θ x) • θ+(x-(inner ℝ θ x) • θ) = x
    abel
  let L : WithLp 2 (ℝ × W) ≃ₗ[ℝ] E :=
    { toFun := f, invFun := g, left_inv := hi, right_inv := hj,
      map_add' := by
        intro x y
        simp only [f,WithLp.add_fst,WithLp.add_snd,Submodule.coe_add,add_smul]
        abel,
      map_smul' := by
        intro a x
        simp only [f,WithLp.smul_fst,WithLp.smul_snd,Submodule.coe_smul,smul_add,
          smul_eq_mul,smul_smul,RingHom.id_apply] }
  have hnorm (x : WithLp 2 (ℝ × W)) : ‖f x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have horth : inner ℝ (x.fst • θ) (x.snd:E) = 0 := by
      rw [real_inner_smul_left,hv,mul_zero]
    calc
      ‖f x‖^2 = ‖x.fst • θ‖^2 + ‖(x.snd:E)‖^2 :=
        show ‖x.fst • θ + (x.snd:E)‖^2 = ‖x.fst • θ‖^2 + ‖(x.snd:E)‖^2 from by
          simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real horth
      _ = ‖x.fst‖^2 + ‖x.snd‖^2 := by rw [norm_smul,hθ,mul_one,Submodule.norm_coe]
      _ = _ := (WithLp.prod_norm_sq_eq_of_L2 x).symm
  let e : WithLp 2 (ℝ × W) ≃ₗᵢ[ℝ] E := { toLinearEquiv := L, norm_map' := hnorm }
  exact ⟨e,fun r v => rfl,fun x => ⟨rfl,rfl⟩⟩

end TuranConvex
