module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import TuranConvex.ManuscriptIntrinsicTangentFieldNormalDerivative
import TuranConvex.CompareShapeVariationSphereNormalization
import TuranConvex.CompareShapeVariationIntrinsicChartLocalIdentity
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
open Filter
open scoped Topology
namespace TuranConvex

/-- Actual spherical covariant Hessian control: the tangent projection
of the intrinsic chart derivative is the covariant Hessian. Its bound
and the pointwise tangent-field bound imply an ambient radial-extension
derivative bound B+M, including the forced normal component. -/
theorem manuscript_intrinsic_tangent_field_radial_derivative_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (hx : ‖x‖ = 1) (G : E → E)
    (htan : ∀ y : E, ‖y‖ = 1 → inner ℝ (G y) y = 0)
    (P : E →L[ℝ] LinearMap.ker ((innerSL ℝ x).toLinearMap))
    (hP : ∀ w : E, (P w:E) = w-inner ℝ x w • x)
    (A : LinearMap.ker ((innerSL ℝ x).toLinearMap) →L[ℝ] E)
    (hA : HasFDerivAt
      (fun z : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        G ((z:E)+Real.sqrt (1-‖(z:E)‖^2) • x)) A 0)
    (B M : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hG : ‖G x‖ ≤ B) (hHessian : ‖P.comp A‖ ≤ M) :
    ∃ D : E →L[ℝ] E,
      HasFDerivAt (fun y : E => G (‖y‖⁻¹ • y)) D x ∧ ‖D‖ ≤ B+M := by
  let K := LinearMap.ker ((innerSL ℝ x).toLinearMap)
  let n : E → E := fun y => ‖y‖⁻¹ • y
  let q : K → E := fun z => G ((z:E)+Real.sqrt (1-‖(z:E)‖^2) • x)
  have hxx : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq,hx,one_pow]
  have hProj (w : E) : ‖P w‖ ≤ ‖w‖ := by
    change ‖(P w:E)‖ ≤ ‖w‖
    rw [hP]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,hx,mul_one,
      real_inner_comm w x,sq_abs]
    nlinarith only [sq_nonneg (inner ℝ x w)]
  have hNormal := manuscript_intrinsic_tangent_field_normal_derivative x hx G htan A hA
  have hAz (z : K) : ‖A z‖ ≤ (B+M)*‖z‖ := by
    have hEq : A z = (P (A z):E)+inner ℝ x (A z) • x := by rw [hP,sub_add_cancel]
    have hTan : ‖P (A z)‖ ≤ M*‖z‖ :=
      ((P.comp A).le_opNorm z).trans (mul_le_mul_of_nonneg_right hHessian (norm_nonneg _))
    have hNorm : |inner ℝ x (A z)| ≤ B*‖z‖ := by
      have hSym : inner ℝ x (A z) = inner ℝ (A z) x := real_inner_comm (A z) x
      rw [hSym,hNormal z,abs_neg]
      exact (abs_real_inner_le_norm (G x) (z:E)).trans
        (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
    calc
      _ = ‖(P (A z):E)+inner ℝ x (A z) • x‖ := congrArg norm hEq
      _ ≤ ‖(P (A z):E)‖+‖inner ℝ x (A z) • x‖ := norm_add_le _ _
      _ ≤ M*‖z‖ + B*‖z‖ := by
        rw [norm_smul,Real.norm_eq_abs,hx,mul_one]
        exact add_le_add hTan hNorm
      _ = _ := by ring
  obtain ⟨Dn,hn,hDn⟩ := compareShapeVariation_unitNormalization_hasFDerivAt x hx
  have hzero : P (n x) = 0 := by
    apply Subtype.ext
    change (P (n x):E) = 0
    rw [show n x = x by simp [n,hx],hP,hxx,one_smul,sub_self]
  have hq : HasFDerivAt q A ((P ∘ n) x) := by
    change HasFDerivAt q A (P (n x))
    rw [hzero]
    exact hA
  have hcomp : HasFDerivAt (q ∘ (P ∘ n)) (A.comp (P.comp Dn)) x :=
    hq.comp x (P.hasFDerivAt.comp x hn)
  have hPD : P.comp Dn = P := by
    ext w
    change (P (Dn w):E) = (P w:E)
    rw [hP (Dn w),hDn,hP w,inner_sub_right,real_inner_smul_right,hxx,mul_one,sub_self,
      zero_smul,sub_zero]
  have heq : (fun y : E => G (n y)) =ᶠ[𝓝 x] (q ∘ (P ∘ n)) := by
    filter_upwards [compareShapeVariation_normalizedSphere_eventuallyIntrinsicChart x hx P hP] with y hy
    exact congrArg G hy
  rw [hPD] at hcomp
  refine ⟨A.comp P,hcomp.congr_of_eventuallyEq heq,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hB hM)
  intro w
  exact (hAz (P w)).trans (mul_le_mul_of_nonneg_left (hProj w) (add_nonneg hB hM))

end TuranConvex
