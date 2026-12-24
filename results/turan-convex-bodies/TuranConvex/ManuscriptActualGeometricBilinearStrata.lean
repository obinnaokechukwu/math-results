module
public import TuranConvex.ActualOrthogonalStratumCasimirEigen
public import TuranConvex.ActualPolynomialTangentGradientAdd
public import TuranConvex.ActualPolynomialSameSphereRestrictionGradient
public import TuranConvex.ManuscriptActualGeometricCovarianceStrata
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric
open scoped ENNReal BigOperators

namespace TuranConvex

/-- The genuine geometric bilinear form decomposes into exact degree
strata. The constant mode contributes zero, since its actual covariance
vanishes, and every positive stratum has the intrinsic Casimir
eigenvalue obtained from true rotations. -/
public theorem manuscript_actual_geometric_bilinear_strata
    (d r : ℕ)
    (s : ℕ→Finset C(sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1,ℝ))
    (hmem : ∀ n,∀ v∈s n,∃ a:Fin (d+1)→ℕ,
      (∑ i,a i)≤2*n ∧ Even (∑ i,a i) ∧ v=actual_sphere_monomial_map (d+1) a)
    (hcover : ∀ n,∀ a:Fin (d+1)→ℕ,(∑ i,a i)≤2*n→Even (∑ i,a i)→actual_sphere_monomial_map (d+1) a∈s n)
    (hMono : Monotone (fun n=>Submodule.span ℝ (↑(s n):Set
      C(sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1,ℝ))))
    (P : MvPolynomial (Fin (d+1)) ℝ)
    (p : ℕ→C(sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1,ℝ))
    (hp : ∀ m,p m∈Submodule.span ℝ (↑(s m):Set C(sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1,ℝ)))
    (hSum : ∀ θ:sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1,
       (∑ i∈Finset.range (r+1),p i θ)=MvPolynomial.eval θ.val.ofLp P)
    (hOrth : let E := EuclideanSpace ℝ (Fin (d+1))
      let S := sphere (0:E) 1
      let μ : Measure E := volume
      let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
      ∀ m v, v∈Submodule.span ℝ (↑(s m):Set C(S,ℝ))→(∫ θ:S,p (m+1) θ*v θ ∂σ)=0) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let D : ℝ := d+1
    let eig := fun m:ℕ=>(2*(m:ℝ))*(2*(m:ℝ)+D-2)
    let F := fun A θ=>MvPolynomial.eval (θ:S).val.ofLp A
    let G := fun A θ=>compareShapeVariation_polynomialTangentGradient (d+1) A (θ:S).val
    ∀ Q : MvPolynomial (Fin (d+1)) ℝ,
      (D/2)*(∫ θ:S,inner ℝ (G P θ) (G Q θ) ∂σ)-
        D^2*((∫ θ:S,F P θ*F Q θ ∂σ)-(∫ θ:S,F P θ ∂σ)*(∫ θ:S,F Q θ ∂σ))=
      ∑ m∈Finset.range (r+1),
        ((D/2)*eig m-D^2*(if m=0 then 0 else 1))*(∫ θ:S,p m θ*F Q θ ∂σ) := by
  classical
  intro E S μ σ D eig F G Q
  let ν := μ.toSphere
  have hν0 : ν univ≠0 := by
    rw [ne_eq,Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  let _ : IsProbabilityMeasure σ := ⟨by
    change ((ν univ)⁻¹ • ν) univ=1
    rw [smul_apply,smul_eq_mul,mul_comm,ENNReal.mul_inv_cancel hν0 (measure_ne_top ν univ)]⟩
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  have hOrth' (m:ℕ) (v:C(S,ℝ))
      (hv:v∈Submodule.span ℝ (↑(s (m-1)):Set C(S,ℝ))) (hm:m≠0) :
        (∫ θ:S,p m θ*v θ ∂σ)=0 := by
    cases m with
    | zero => exact (hm rfl).elim
    | succ m => exact hOrth m v hv
  choose A _hAdeg _hApar hAval _hAEig hAGrad using fun m:ℕ=>
    actual_orthogonal_stratum_casimir_eigen (d+1) m (Nat.succ_pos d)
      s hmem hcover hMono (p m) (hp m) (hOrth' m)
  let R := Finset.range (r+1)
  have hAdd (U V:MvPolynomial (Fin (d+1)) ℝ) (θ:S) :
      G (U+V) θ=G U θ+G V θ :=
    actual_polynomial_tangent_gradient_add (d+1) U V θ.val
  have hG0 (θ:S) : G 0 θ=0 := by
    have h := hAdd 0 0 θ
    rw [zero_add] at h
    exact add_right_cancel (show G 0 θ+G 0 θ=0+G 0 θ by simpa using h.symm)
  have hGSum (u:Finset ℕ) (θ:S) : G (∑ m∈u,A m) θ=∑ m∈u,G (A m) θ := by
    induction u using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hG0 θ
    | insert m u hm ih =>
      rw [Finset.sum_insert hm,Finset.sum_insert hm,hAdd,ih]
  have hSame (x:E) (hx:‖x‖=1) :
      MvPolynomial.eval x.ofLp P=MvPolynomial.eval x.ofLp (∑ m∈R,A m) := by
    let θ:S := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    rw [map_sum]
    change F P θ=∑ m∈R,F (A m) θ
    calc
      _ = ∑ m∈R,p m θ := (hSum θ).symm
      _ = _ := Finset.sum_congr rfl (fun m _=>hAval m θ)
  have hG (θ:S) : G P θ=∑ m∈R,G (A m) θ := by
    have h := actual_polynomial_same_sphere_restriction_gradient (d+1) P
      (∑ m∈R,A m) hSame θ.val (mem_sphere_zero_iff_norm.mp θ.property)
    exact h.trans (hGSum R θ)
  have hFc (U:MvPolynomial (Fin (d+1)) ℝ) : Continuous (F U) :=
    (compareShapeVariation_euclideanPolynomial_contDiff (d+1) U).continuous.comp continuous_subtypeVal
  have hGc (U:MvPolynomial (Fin (d+1)) ℝ) : Continuous (G U) :=
    (compareShapeVariation_polynomialTangentGradient_properties (d+1) U).1.comp continuous_subtypeVal
  have hI (u:S→ℝ) (hu:Continuous u) : Integrable u σ :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGrad (m:ℕ) : (∫ θ:S,inner ℝ (G (A m) θ) (G Q θ) ∂σ)=
      eig m*(∫ θ:S,p m θ*F Q θ ∂σ) := by
    simpa only [eig,D,Nat.cast_succ] using hAGrad m Q
  have hGradSum : (∫ θ:S,inner ℝ (G P θ) (G Q θ) ∂σ)=
      ∑ m∈R,eig m*(∫ θ:S,p m θ*F Q θ ∂σ) := by
    simp_rw [hG,sum_inner]
    rw [integral_finsetSum _ (fun m _=>hI _ ((hGc (A m)).inner (hGc Q)))]
    exact Finset.sum_congr rfl (fun m _=>hGrad m)
  let fC : C(S,ℝ) := ⟨F P,hFc P⟩
  let qC : C(S,ℝ) := ⟨F Q,hFc Q⟩
  have hSumC : (∑ m∈R,p m)=fC := by
    ext θ
    change (∑ m∈R,p m) θ=F P θ
    rw [show (∑ m∈R,p m) θ=∑ m∈R,p m θ from
      map_sum (FunLike.evalAddMonoidHom C(S,ℝ) θ) _ _]
    exact hSum θ
  have hCov : (∫ θ:S,F P θ*F Q θ ∂σ)-(∫ θ:S,F P θ ∂σ)*(∫ θ:S,F Q θ ∂σ)=
      ∑ m∈R,(if m=0 then 0 else 1)*(∫ θ:S,p m θ*F Q θ ∂σ) :=
    manuscript_actual_geometric_covariance_strata d r s hmem hcover hMono fC p hp hSumC hOrth qC
  rw [hGradSum,hCov,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  ring

end TuranConvex
