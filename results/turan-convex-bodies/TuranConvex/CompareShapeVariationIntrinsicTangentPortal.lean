module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Analysis.InnerProductSpace.Basic

public section

namespace TuranConvex

theorem compareShapeVariation_unitTangentPortal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (hx : ‖x‖ = 1) :
    ∃ P : E →L[ℝ] LinearMap.ker ((innerSL ℝ x).toLinearMap),
      ∀ w : E, (P w : E) = w - inner ℝ x w • x := by
  let L : E →L[ℝ] ℝ := innerSL ℝ x
  let J : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - L.smulRight x
  have hJ (w : E) : J w = w - inner ℝ x w • x := by
    change w - L w • x = w - inner ℝ x w • x
    rw [show L w = inner ℝ x w from innerSL_apply_apply ℝ x w]
  have hmem (w : E) : J w ∈ LinearMap.ker L.toLinearMap := by
    change L (J w) = 0
    rw [hJ]
    change inner ℝ x (w - inner ℝ x w • x) = 0
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx,
      one_pow, mul_one, sub_self]
  exact ⟨J.codRestrict (LinearMap.ker L.toLinearMap) hmem, fun w =>
    (ContinuousLinearMap.coe_codRestrict_apply J _ hmem w).trans (hJ w)⟩

end TuranConvex
