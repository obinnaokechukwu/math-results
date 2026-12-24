module
public import TuranConvex.ActualCasimirPolynomialWedgeSum
public import TuranConvex.ActualPolynomialRotationSkewAdjoint
public import TuranConvex.ActualUnitTangentWedgePairing
import TuranConvex.ManuscriptActualPolynomialIntrinsicChartDerivative
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric
open scoped ENNReal BigOperators

namespace TuranConvex

/-- True sphere integration by parts for the actual polynomial Casimir:
its pairing with a polynomial restriction equals the intrinsic gradient
energy bilinear form. This uses actual Haar rotation invariance, not an
assumed Laplace spectral theorem. -/
public theorem actual_casimir_gradient_pairing
    (d : ℕ) (hd : 0<d) (P Q : MvPolynomial (Fin d) ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    (∫ θ:S,MvPolynomial.eval θ.val.ofLp (actual_casimir_polynomial d P)*
        MvPolynomial.eval θ.val.ofLp Q ∂σ)=
      ∫ θ:S,inner ℝ (compareShapeVariation_polynomialTangentGradient d P θ.val)
          (compareShapeVariation_polynomialTangentGradient d Q θ.val) ∂σ := by
  classical
  intro E S μ σ
  let F := fun (p:MvPolynomial (Fin d) ℝ) (θ:S)=>MvPolynomial.eval θ.val.ofLp p
  let G := fun (p:MvPolynomial (Fin d) ℝ) (θ:S)=>compareShapeVariation_polynomialTangentGradient d p θ.val
  let R := fun i j:Fin d=>actual_rotation_polynomial d i j P
  let A := fun i j:Fin d=>fun θ:S=>F (actual_rotation_polynomial d i j (R i j)) θ*F Q θ
  let W := fun i j:Fin d=>fun θ:S=>actual_polynomial_wedge d i j P θ.val*
    actual_polynomial_wedge d i j Q θ.val
  let ν := μ.toSphere
  let k : Fin d := ⟨0,hd⟩
  let e:E := EuclideanSpace.basisFun (Fin d) ℝ k
  have : Nontrivial E := ⟨⟨0,e,by
    intro he
    have hh : ‖e‖=1 := (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one k
    rw [← he,norm_zero] at hh
    exact zero_ne_one hh⟩⟩
  have hν0 : ν univ≠0 := by
    rw [ne_eq,Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  let _ : IsProbabilityMeasure σ := ⟨by
    change ((ν univ)⁻¹ • ν) univ=1
    rw [smul_apply,smul_eq_mul,mul_comm,ENNReal.mul_inv_cancel hν0 (measure_ne_top ν univ)]⟩
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  have hFc (p:MvPolynomial (Fin d) ℝ) : Continuous (F p) :=
    (compareShapeVariation_euclideanPolynomial_contDiff d p).continuous.comp continuous_subtypeVal
  have hAi (i j:Fin d) : Integrable (A i j) σ :=
    ((hFc _).mul (hFc _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hSkew (i j:Fin d) (hij:i≠j) :
      (∫ θ:S,A i j θ ∂σ)=-(∫ θ:S,W i j θ ∂σ) := by
    have h := actual_polynomial_rotation_skew_adjoint d hd i j hij (R i j) Q
    change (∫ θ:S,actual_polynomial_wedge d i j (R i j) θ.val*F Q θ ∂σ)=
      -(∫ θ:S,F (R i j) θ*actual_polynomial_wedge d i j Q θ.val ∂σ) at h
    have hA (θ:S) : A i j θ=actual_polynomial_wedge d i j (R i j) θ.val*F Q θ := by
      dsimp only [A,F]
      rw [actual_rotation_polynomial_eval d i j hij]
    have hW (θ:S) : F (R i j) θ*actual_polynomial_wedge d i j Q θ.val=W i j θ := by
      dsimp only [F,R,W]
      rw [actual_rotation_polynomial_eval d i j hij]
    have hLeft : A i j=fun θ:S=>actual_polynomial_wedge d i j (R i j) θ.val*F Q θ := funext hA
    have hRight : (fun θ:S=>F (R i j) θ*actual_polynomial_wedge d i j Q θ.val)=W i j := funext hW
    rw [hLeft]
    rw [hRight] at h
    exact h
  have hWi (i j:Fin d) (hij:i≠j) : Integrable (W i j) σ := by
    have hEq : W i j=fun θ:S=>F (R i j) θ*F (actual_rotation_polynomial d i j Q) θ := by
      funext θ
      dsimp only [W,F,R]
      rw [actual_rotation_polynomial_eval d i j hij,actual_rotation_polynomial_eval d i j hij]
    rw [hEq]
    exact ((hFc _).mul (hFc _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hSum (θ:S) :
      (∑ i:Fin d,∑ j∈Finset.univ.erase i,W i j θ)=
      2*inner ℝ (G P θ) (G Q θ) := by
    have hx : ‖θ.val‖=1 := mem_sphere_zero_iff_norm.mp θ.property
    have hGP : inner ℝ (G P θ) θ.val=0 :=
      (compareShapeVariation_polynomialTangentGradient_properties d P).2 θ.val hx
    have hGQ : inner ℝ (G Q θ) θ.val=0 :=
      (compareShapeVariation_polynomialTangentGradient_properties d Q).2 θ.val hx
    exact actual_unit_tangent_wedge_pairing d θ.val (G P θ) (G Q θ) hx hGP hGQ
  have hP (θ:S) : F (actual_casimir_polynomial d P) θ*F Q θ=
      (-(1:ℝ)/2)*(∑ i:Fin d,∑ j∈Finset.univ.erase i,A i j θ) := by
    dsimp only [F,actual_casimir_polynomial]
    rw [map_mul,MvPolynomial.eval_C,map_sum]
    simp_rw [map_sum,mul_assoc,Finset.sum_mul]
    rfl
  change (∫ θ:S,F (actual_casimir_polynomial d P) θ*F Q θ ∂σ)=_
  have hP' : (fun θ:S=>F (actual_casimir_polynomial d P) θ*F Q θ)=
      fun θ:S=>(-(1:ℝ)/2)*(∑ i:Fin d,∑ j∈Finset.univ.erase i,A i j θ) := funext hP
  rw [hP',integral_const_mul]
  have hAInt (i:Fin d) :
      (∫ θ:S,∑ j∈Finset.univ.erase i,A i j θ ∂σ)=
        ∑ j∈Finset.univ.erase i,∫ θ:S,A i j θ ∂σ :=
    integral_finsetSum _ (fun j _=>hAi i j)
  have hWInt (i:Fin d) :
      (∫ θ:S,∑ j∈Finset.univ.erase i,W i j θ ∂σ)=
        ∑ j∈Finset.univ.erase i,∫ θ:S,W i j θ ∂σ :=
    integral_finsetSum _ (fun j hj=>hWi i j (Finset.ne_of_mem_erase hj).symm)
  have hAall :
      (∫ θ:S,∑ i:Fin d,∑ j∈Finset.univ.erase i,A i j θ ∂σ)=
        ∑ i:Fin d,∑ j∈Finset.univ.erase i,∫ θ:S,A i j θ ∂σ := by
    rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hAi i j))]
    simp_rw [hAInt]
  have hWall :
      (∫ θ:S,∑ i:Fin d,∑ j∈Finset.univ.erase i,W i j θ ∂σ)=
        ∑ i:Fin d,∑ j∈Finset.univ.erase i,∫ θ:S,W i j θ ∂σ := by
    rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j hj=>
      hWi i j (Finset.ne_of_mem_erase hj).symm))]
    simp_rw [hWInt]
  have hNeg : (∑ i:Fin d,∑ j∈Finset.univ.erase i,∫ θ:S,A i j θ ∂σ)=
      -(∑ i:Fin d,∑ j∈Finset.univ.erase i,∫ θ:S,W i j θ ∂σ) := by
    simp_rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j hj
    exact hSkew i j (Finset.ne_of_mem_erase hj).symm
  rw [hAall,hNeg,← hWall]
  have hCon : (∫ θ:S,∑ i:Fin d,∑ j∈Finset.univ.erase i,W i j θ ∂σ)=
      2*(∫ θ:S,inner ℝ (G P θ) (G Q θ) ∂σ) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ hSum)
  rw [hCon]
  ring

end TuranConvex
