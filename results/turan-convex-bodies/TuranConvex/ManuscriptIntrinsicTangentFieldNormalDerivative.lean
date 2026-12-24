module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import TuranConvex.CompareShapeVariationPhysicalTangentChart
import TuranConvex.CompareShapeVariationChartRayDerivative
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

public section
open Filter
open scoped Topology
namespace TuranConvex

/-- The ambient derivative of a tangent sphere field has normal
component exactly minus its pairing with the input tangent direction.
This is the intrinsic Hessian-to-ambient gradient derivative relation,
proved by differentiating actual tangent charts. -/
theorem manuscript_intrinsic_tangent_field_normal_derivative
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (hx : ‖x‖ = 1) (G : E → E)
    (htan : ∀ y : E, ‖y‖ = 1 → inner ℝ (G y) y = 0)
    (A : LinearMap.ker ((innerSL ℝ x).toLinearMap) →L[ℝ] E)
    (hA : HasFDerivAt
      (fun z : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        G ((z:E)+Real.sqrt (1-‖(z:E)‖^2) • x)) A 0) :
    ∀ z : LinearMap.ker ((innerSL ℝ x).toLinearMap),
      inner ℝ (A z) x = -inner ℝ (G x) (z:E) := by
  let K := LinearMap.ker ((innerSL ℝ x).toLinearMap)
  intro z
  let v := (z:E)
  let c : ℝ → E := fun t => t•v+Real.sqrt (1-t^2*‖v‖^2)•x
  have hz : inner ℝ x v = 0 := z.property
  have hc : HasDerivAt c v 0 := by
    have hh := compareShapeVariation_positiveChartRay_hasDerivAt x v 0 (by norm_num)
    have hzero : v+((-(2*(0:ℝ)*‖v‖^2))/(2*Real.sqrt (1-(0:ℝ)^2*‖v‖^2))) • x = v := by
      norm_num
    change HasDerivAt c (v+((-(2*(0:ℝ)*‖v‖^2))/(2*Real.sqrt (1-(0:ℝ)^2*‖v‖^2))) • x) 0 at hh
    rw [hzero] at hh
    exact hh
  have hc0 : c 0 = x := by simp [c]
  have hzD : HasDerivAt (fun t : ℝ => t • z) z 0 := by
    simpa only [id,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const z
  let q : K → E := fun w => G ((w:E)+Real.sqrt (1-‖(w:E)‖^2)•x)
  have hQ : HasFDerivAt q A ((fun t : ℝ => t • z) 0) := by
    change HasFDerivAt q A (0 • z)
    rw [zero_smul]
    exact hA
  have hComp := hQ.comp_hasDerivAt 0 hzD
  have heq : (fun t : ℝ => q (t • z)) = (fun t : ℝ => G (c t)) := by
    funext t
    change G (t•v+Real.sqrt (1-‖t•v‖^2)•x) = _
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  change HasDerivAt (fun t : ℝ => q (t • z)) (A z) 0 at hComp
  rw [heq] at hComp
  have hI := HasDerivAt.inner ℝ hComp hc
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, t^2*‖v‖^2 < 1 := by
    have hcont : ContinuousAt (fun t : ℝ => t^2*‖v‖^2) 0 :=
      ((continuous_id.pow 2).mul continuous_const).continuousAt
    have hAt : (0:ℝ)^2*‖v‖^2 < 1 := by norm_num
    exact hcont.eventually_mem (s := Set.Iio 1) (gt_mem_nhds hAt)
  have hZero : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 0] (fun t => inner ℝ (G (c t)) (c t)) := by
    filter_upwards [hNear] with t ht
    have hvorth : inner ℝ x (t•v) = 0 := by rw [inner_smul_right,hz,mul_zero]
    have hvsmall : ‖t•v‖^2 < 1 := by
      rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      exact ht
    have hu := (compareShapeVariation_tangentChart_trialNormal x (t•v) hx hvorth hvsmall).2.1
    have hcu : ‖c t‖ = 1 := by
      change ‖t•v+Real.sqrt (1-t^2*‖v‖^2)•x‖ = 1
      rw [← sq_abs t,← mul_pow,← Real.norm_eq_abs,← norm_smul]
      exact hu
    exact (htan (c t) hcu).symm
  have hConst := hI.congr_of_eventuallyEq hZero
  have hDeriv := hConst.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  rw [hc0] at hDeriv
  change inner ℝ (G x) v + inner ℝ (A z) x = 0 at hDeriv
  linarith

end TuranConvex
