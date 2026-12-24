module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring

namespace TuranConvex

/-- The real transverse two-frame for the literal spherical latitude.
It applies without coordinates and in ambient dimension two as well.
The axial decomposition pays both the cap and central derivative signs. -/
public theorem manuscript_actual_latitude_two_frame
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ η : E) (hθ : ‖θ‖=1) (hη : ‖η‖=1) (ho : inner ℝ θ η=0)
    (a b : ℝ) (hab : a^2+b^2=1) :
    let u := a • θ + b • η
    let w := b • θ + (-a) • η
    ‖u‖=1 ∧ ‖w‖=1 ∧ inner ℝ u w=0 ∧ θ=a • u+b • w := by
  intro u w
  have ho' : inner ℝ η θ=0 := (real_inner_comm _ _).trans ho
  have hθθ : inner ℝ θ θ=1 := by rw [real_inner_self_eq_norm_sq,hθ,one_pow]
  have hηη : inner ℝ η η=1 := by rw [real_inner_self_eq_norm_sq,hη,one_pow]
  have hNorm (x y : ℝ) (hxy : x^2+y^2=1) : ‖x • θ+y • η‖=1 := by
    have hOrth : inner ℝ (x • θ) (y • η)=0 := by
      rw [real_inner_smul_left,real_inner_smul_right,ho,mul_zero,mul_zero]
    have hSq : ‖x • θ+y • η‖^2=1 := by
      have hS := norm_add_sq_eq_norm_sq_add_norm_sq_real hOrth
      simpa only [norm_smul,Real.norm_eq_abs,hθ,hη,mul_one,← pow_two,sq_abs,hxy] using hS
    have hs : ‖x • θ+y • η‖^2=(1:ℝ)^2 := hSq.trans (one_pow 2).symm
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hs
  have hab' : b^2+(-a)^2=1 := by rw [neg_sq,add_comm,hab]
  refine ⟨hNorm a b hab,hNorm b (-a) hab',?_,?_⟩
  · simp only [u,w,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      hθθ,hηη,ho,ho',mul_one,mul_zero,zero_add,add_zero]
    ring
  · simp only [u,w,smul_add,smul_smul]
    rw [add_add_add_comm,← add_smul,← add_smul]
    have h₁ : a*a+b*b=1 := by simpa only [pow_two] using hab
    have h₂ : a*b+b*(-a)=0 := by ring
    rw [h₁,h₂,one_smul,zero_smul,add_zero]

end TuranConvex
