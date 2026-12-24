module
public import TuranConvex.ManuscriptActualPolynomialIntrinsicChartDerivative
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Metric Set
open scoped Topology
namespace TuranConvex

/-- True projected polynomial gradients agree when their sphere
restrictions agree. The literal tangent chart stays on the sphere near
zero; uniqueness of the actual derivative and tangency remove any
dependence on an ambient representative. -/
public theorem actual_polynomial_same_sphere_restriction_gradient
    (d : ℕ) (P Q : MvPolynomial (Fin d) ℝ)
    (he : ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖=1 →
      MvPolynomial.eval y.ofLp P=MvPolynomial.eval y.ofLp Q)
    (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖=1) :
    compareShapeVariation_polynomialTangentGradient d P x=
      compareShapeVariation_polynomialTangentGradient d Q x := by
  let E := EuclideanSpace ℝ (Fin d)
  let K := LinearMap.ker ((innerSL ℝ x).toLinearMap)
  let G := compareShapeVariation_polynomialTangentGradient d P x
  let H := compareShapeVariation_polynomialTangentGradient d Q x
  let chart := fun v:K=>(v:E)+Real.sqrt (1-‖(v:E)‖^2)•x
  have hG : inner ℝ G x=0 := (compareShapeVariation_polynomialTangentGradient_properties d P).2 x hx
  have hH : inner ℝ H x=0 := (compareShapeVariation_polynomialTangentGradient_properties d Q).2 x hx
  have hDg : HasFDerivAt (fun v:K=>MvPolynomial.eval (chart v).ofLp P)
      ((innerSL ℝ G).comp K.subtypeL) 0 :=
    manuscript_actual_polynomial_intrinsic_chart_derivative d P x
  have hDh : HasFDerivAt (fun v:K=>MvPolynomial.eval (chart v).ofLp Q)
      ((innerSL ℝ H).comp K.subtypeL) 0 :=
    manuscript_actual_polynomial_intrinsic_chart_derivative d Q x
  have hEq : (fun v:K=>MvPolynomial.eval (chart v).ofLp Q)=ᶠ[𝓝 (0:K)]
      (fun v:K=>MvPolynomial.eval (chart v).ofLp P) := by
    filter_upwards [Metric.ball_mem_nhds (0:K) zero_lt_one] with v hv
    have hsmall : ‖(v:E)‖<1 := by
      have hdist : dist v 0<1 := hv
      rw [dist_zero_right] at hdist
      exact hdist
    have hvx : inner ℝ (v:E) x=0 := by
      rw [real_inner_comm]
      exact v.property
    have hnon : 0≤1-‖(v:E)‖^2 := by nlinarith only [hsmall,norm_nonneg (v:E)]
    have hsq : ‖chart v‖^2=1 := by
      dsimp only [chart]
      rw [norm_add_sq_real,real_inner_smul_right,hvx,norm_smul,
        Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),hx,mul_one,Real.sq_sqrt hnon]
      ring
    have hn : ‖chart v‖=1 := by nlinarith only [hsq,norm_nonneg (chart v)]
    exact (he (chart v) hn).symm
  have hLin := (hDg.congr_of_eventuallyEq hEq).unique hDh
  have hw : G-H ∈ K := by
    change inner ℝ x (G-H)=0
    rw [inner_sub_right,real_inner_comm G x,real_inner_comm H x,hG,hH,sub_self]
  let w : K := ⟨G-H,hw⟩
  have hh := congrArg (fun L:K→L[ℝ] ℝ=>L w) hLin
  change inner ℝ G (G-H)=inner ℝ H (G-H) at hh
  have hz : inner ℝ (G-H) (G-H)=0 := by rw [inner_sub_left,hh,sub_self]
  rw [real_inner_self_eq_norm_sq] at hz
  have hnorm : ‖G-H‖=0 := by nlinarith only [hz,norm_nonneg (G-H)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

end TuranConvex
