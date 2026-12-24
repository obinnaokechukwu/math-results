module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Group.Bounded

open Set Filter
namespace TuranConvex

/-- The actual common compact-support interval and exact directional
derivative along the literal affine line of a unit axis. -/
public theorem manuscript_actual_compact_affine_line_derivative_rows
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ : E) (hθ : ‖θ‖=1) (F : E → ℂ)
    (hFD : Differentiable ℝ F) (hFC : HasCompactSupport F) :
    let D := fun y : E => fderiv ℝ F y θ
    ∃ R>0, ∀ v : E, inner ℝ θ v=0 →
      (∀ r : ℝ, HasDerivAt (fun u : ℝ => F (u • θ+v)) (D (r • θ+v)) r) ∧
      (∀ r : ℝ, R≤|r| → F (r • θ+v)=0) ∧
      (∀ r : ℝ, R≤|r| → D (r • θ+v)=0) := by
  intro D
  obtain ⟨R,hRpos,hR⟩ := hFC.isCompact.isBounded.exists_pos_norm_lt
  refine ⟨R,hRpos,?_⟩
  intro v hV
  have hSelf : inner ℝ θ θ=1 := by rw [real_inner_self_eq_norm_sq,hθ,one_pow]
  have hInner (r : ℝ) : inner ℝ θ (r • θ+v)=r := by
    rw [inner_add_right,real_inner_smul_right,hSelf,mul_one,hV,add_zero]
  have hOutside (r : ℝ) (hr : R≤|r|) : (r • θ+v) ∉ tsupport F := by
    intro hMem
    have hN : |r| ≤ ‖(r • θ+v)‖ := by
      calc
        |r| = |inner ℝ θ ((r • θ+v))| := by rw [hInner]
        _ ≤ ‖θ‖ * ‖(r • θ+v)‖ := abs_real_inner_le_norm _ _
        _ = _ := by rw [hθ,one_mul]
    exact (not_lt_of_ge (hr.trans hN)) (hR _ hMem)
  have hFout (r : ℝ) (hr : R≤|r|) : F ((r • θ+v))=0 :=
    image_eq_zero_of_notMem_tsupport (hOutside r hr)
  have hDout (r : ℝ) (hr : R≤|r|) : D ((r • θ+v))=0 := by
    calc
      D ((r • θ+v)) = (0 : E →L[ℝ] ℂ) θ :=
        congrArg (fun q : E →L[ℝ] ℂ => q θ)
          (fderiv_of_notMem_tsupport ℝ (hOutside r hr))
      _ = 0 := rfl
  have hBD (r : ℝ) :
      HasDerivAt (fun u : ℝ => u • θ+v) θ r := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id r).smul_const θ).add_const v)
  have hFDv (r : ℝ) :
      HasDerivAt (fun u : ℝ => F (u • θ+v)) (D ((r • θ+v))) r :=
    (hFD ((r • θ+v))).hasFDerivAt.comp_hasDerivAt r (hBD r)
  exact ⟨hFDv,hFout,hDout⟩

end TuranConvex
