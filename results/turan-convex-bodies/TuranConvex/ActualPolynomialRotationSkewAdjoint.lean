module
public import TuranConvex.ManuscriptActualSphereWedgeIntegralZero
public import TuranConvex.ActualPolynomialWedgeProductRule
import TuranConvex.ManuscriptActualPolynomialIntrinsicChartDerivative
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Set Metric
open scoped ENNReal
namespace TuranConvex

/-- True Haar rotation skew-adjointness for actual polynomial
restrictions. The integral of the genuine product rotation derivative
vanishes; the exact Leibniz rule yields the desired integration by parts
without a manifold harmonic theorem. -/
public theorem actual_polynomial_rotation_skew_adjoint
    (d : ℕ) (hd : 0<d) (i j:Fin d) (hij:i≠j)
    (P Q : MvPolynomial (Fin d) ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    (∫ θ:S,actual_polynomial_wedge d i j P θ.val*MvPolynomial.eval θ.val.ofLp Q ∂σ)=
      -(∫ θ:S,MvPolynomial.eval θ.val.ofLp P*actual_polynomial_wedge d i j Q θ.val ∂σ) := by
  intro E S μ ν σ
  let k : Fin d := ⟨0,hd⟩
  let e : S := ⟨EuclideanSpace.basisFun (Fin d) ℝ k,by
    rw [mem_sphere,dist_zero_right]
    exact (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one k⟩
  let F := fun (p:MvPolynomial (Fin d) ℝ) (x:E)=>MvPolynomial.eval x.ofLp p
  let G := fun (p:MvPolynomial (Fin d) ℝ)=>compareShapeVariation_polynomialTangentGradient d p
  have hFc (p:MvPolynomial (Fin d) ℝ) : Continuous (F p) :=
    (compareShapeVariation_euclideanPolynomial_contDiff d p).continuous
  have hGc (p:MvPolynomial (Fin d) ℝ) : Continuous (G p) :=
    (compareShapeVariation_polynomialTangentGradient_properties d p).1
  let H : C(S,E) := ⟨fun θ=>G (P*Q) θ.val,(hGc (P*Q)).comp continuous_subtypeVal⟩
  have hTang (θ:S) : inner ℝ (H θ) θ.val=0 :=
    (compareShapeVariation_polynomialTangentGradient_properties d (P*Q)).2 θ.val
      (mem_sphere_zero_iff_norm.mp θ.property)
  have hDeriv (θ:S) : HasFDerivAt
      (fun z:LinearMap.ker ((innerSL ℝ θ.val).toLinearMap)=>
        F (P*Q) ((z:E)+Real.sqrt (1-‖(z:E)‖^2)•θ.val))
      ((innerSL ℝ (H θ)).comp (LinearMap.ker ((innerSL ℝ θ.val).toLinearMap)).subtypeL) 0 :=
    manuscript_actual_polynomial_intrinsic_chart_derivative d (P*Q) θ.val
  have hZero := manuscript_actual_sphere_wedge_integral_zero d hd i j hij e
    (F (P*Q)) H ((hFc (P*Q)).comp continuous_subtypeVal) hTang hDeriv
  change (∫ θ:S,actual_polynomial_wedge d i j (P*Q) θ.val ∂σ)=0 at hZero
  have : Nontrivial E := ⟨⟨0,e.val,by
    intro he
    have hh : ‖e.val‖=1 := mem_sphere_zero_iff_norm.mp e.property
    rw [← he,norm_zero] at hh
    exact zero_ne_one hh⟩⟩
  have hν0 : ν univ≠0 := by
    rw [ne_eq,Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  let _ : IsProbabilityMeasure σ := ⟨by
    change ((ν univ)⁻¹ • ν) univ=1
    rw [smul_apply,smul_eq_mul,mul_comm,ENNReal.mul_inv_cancel hν0 (measure_ne_top ν univ)]⟩
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  have hxC (l:Fin d) : Continuous (fun θ:S=>θ.val l) :=
    (PiLp.continuous_apply 2 _ l).comp continuous_subtypeVal
  have hWc (p:MvPolynomial (Fin d) ℝ) : Continuous (fun θ:S=>actual_polynomial_wedge d i j p θ.val) := by
    change Continuous (fun θ:S=>θ.val j*G p θ.val i-θ.val i*G p θ.val j)
    exact ((hxC j).mul ((PiLp.continuous_apply 2 _ i).comp ((hGc p).comp continuous_subtypeVal))).sub
      ((hxC i).mul ((PiLp.continuous_apply 2 _ j).comp ((hGc p).comp continuous_subtypeVal)))
  have h1 : Integrable (fun θ:S=>F P θ.val*actual_polynomial_wedge d i j Q θ.val) σ :=
    (((hFc P).comp continuous_subtypeVal).mul (hWc Q)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun θ:S=>F Q θ.val*actual_polynomial_wedge d i j P θ.val) σ :=
    (((hFc Q).comp continuous_subtypeVal).mul (hWc P)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq (θ:S) : actual_polynomial_wedge d i j (P*Q) θ.val =
      F P θ.val*actual_polynomial_wedge d i j Q θ.val+
      F Q θ.val*actual_polynomial_wedge d i j P θ.val :=
    actual_polynomial_wedge_product_rule d i j P Q θ.val
  have hIntegral : (∫ θ:S,actual_polynomial_wedge d i j (P*Q) θ.val ∂σ)=
      (∫ θ:S,F P θ.val*actual_polynomial_wedge d i j Q θ.val ∂σ)+
      (∫ θ:S,F Q θ.val*actual_polynomial_wedge d i j P θ.val ∂σ) := by
    rw [← integral_add h1 h2]
    exact integral_congr_ae (ae_of_all _ heq)
  rw [hIntegral] at hZero
  have hEq : (fun θ:S=>actual_polynomial_wedge d i j P θ.val*F Q θ.val)=
      (fun θ:S=>F Q θ.val*actual_polynomial_wedge d i j P θ.val) :=
    funext (fun θ=>mul_comm _ _)
  change (∫ θ:S,actual_polynomial_wedge d i j P θ.val*F Q θ.val ∂σ)=_
  rw [hEq]
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm]
  exact hZero

end TuranConvex
