module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Real.Sqrt
import TuranConvex.CompareShapeVariationSphereNormalization
import TuranConvex.CompareShapeVariationIntrinsicChartLocalIdentity

public section

open Filter
open scoped Topology

namespace TuranConvex

theorem compareShapeVariation_intrinsicChart_derivativeOfRadialExtension
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x g : E) (F : E → ℝ) (hx : ‖x‖ = 1) (hg : inner ℝ g x = 0)
    (P : E →L[ℝ] LinearMap.ker ((innerSL ℝ x).toLinearMap))
    (hP : ∀ w : E, (P w : E) = w - inner ℝ x w • x)
    (hF : HasFDerivAt
      (fun z : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        F ((z : E) + Real.sqrt (1-‖(z : E)‖^2) • x))
      ((innerSL ℝ g).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0) :
    HasFDerivAt (fun y : E => F (‖y‖⁻¹ • y)) (innerSL ℝ g) x := by
  let K := LinearMap.ker ((innerSL ℝ x).toLinearMap)
  let n : E → E := fun y => ‖y‖⁻¹ • y
  let A : K →L[ℝ] ℝ := (innerSL ℝ g).comp K.subtypeL
  let f : K → ℝ := fun z => F ((z : E) + Real.sqrt (1-‖(z : E)‖^2) • x)
  obtain ⟨D, hn, hD⟩ := compareShapeVariation_unitNormalization_hasFDerivAt x hx
  have hn' : HasFDerivAt n D x := hn
  have hθθ : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hzero : P (n x) = 0 := by
    apply Subtype.ext
    change (P (n x) : E) = 0
    rw [show n x = x by simp [n, hx], hP, hθθ, one_smul, sub_self]
  have hf : HasFDerivAt f A ((P ∘ n) x) := by
    change HasFDerivAt f A (P (n x))
    rw [hzero]
    exact hF
  have hcomp : HasFDerivAt (f ∘ (P ∘ n)) (A.comp (P.comp D)) x :=
    hf.comp x (P.hasFDerivAt.comp x hn')
  have hclm : A.comp (P.comp D) = innerSL ℝ g := by
    ext w
    change inner ℝ g (P (D w) : E) = inner ℝ g w
    rw [hP, inner_sub_right, real_inner_smul_right, hg, mul_zero, sub_zero,
      hD, inner_sub_right, real_inner_smul_right, hg, mul_zero, sub_zero]
  have heq : (fun y : E => F (n y)) =ᶠ[𝓝 x] (f ∘ (P ∘ n)) := by
    filter_upwards [compareShapeVariation_normalizedSphere_eventuallyIntrinsicChart x hx P hP]
      with y hy
    exact congrArg F hy
  rw [hclm] at hcomp
  exact hcomp.congr_of_eventuallyEq heq

end TuranConvex
