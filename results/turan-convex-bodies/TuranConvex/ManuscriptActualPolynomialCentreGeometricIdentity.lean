module
public import TuranConvex.ManuscriptActualCentreFromProjectionStrata
public import TuranConvex.ActualEvenPolynomialProjectionFiltration
public import TuranConvex.ManuscriptActualGeometricBilinearStrata
public import TuranConvex.FiniteProjectionAccumulatedWeight
public import TuranConvex.RadialInverseGramNormSum
public import TuranConvex.OrthogonalStratumSelfPairing
public import TuranConvex.ManuscriptActualGeometricBSymmDiag
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open MeasureTheory Set Metric
open scoped ENNReal BigOperators

namespace TuranConvex

/-- Direct finite centre identity for every actual even polynomial.
Both the actual Fourier squared norm and its actual mixed moment
functional equal the genuine geometric Q and B, without any
strong-H Taylor estimate or latitude assumption. -/
public theorem manuscript_actual_polynomial_centre_geometric_identity
    (d : ℕ) (P : MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ z:Fin (d+1)→ℝ,MvPolynomial.eval (fun i=>-z i) P=MvPolynomial.eval z P) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let B := closedBall (0:E) 1
    let b := μ.real B
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0,by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let κ := b*((2*Real.pi)^(d+1))⁻¹
    let f := fun (p:MvPolynomial (Fin (d+1)) ℝ) (θ:S)=>MvPolynomial.eval θ.val.ofLp p
    let g := fun (p:MvPolynomial (Fin (d+1)) ℝ) (θ:S)=>compareShapeVariation_polynomialTangentGradient (d+1) p θ.val
    ∃ (r:ℕ) (q:S→Fin (r+1)→ℝ), (∀ k,Continuous (fun θ=>q θ k)) ∧
      let R := fun (θ:S) (t:ℝ)=>Complex.ofReal b⁻¹*
        compareShapeVariation_manuscriptLiteralFourier
          (manuscriptBallPolynomialDensity (d+1) r (q θ)) (t•(e:E))
      (∫ θ:S,κ*(∫ ξ:E,‖R θ ‖ξ‖‖^2 ∂μ) ∂σ)=manuscript_actual_C1_geometric_Q d (f P) (g P) ∧
      (∀ Q:MvPolynomial (Fin (d+1)) ℝ,
        manuscript_actual_mixed_moment_functional d r q (f Q)=
          manuscript_actual_C1_geometric_B d (f P) (f Q) (g P) (g Q)) := by
  classical
  intro E S μ B b σ e κ f g
  let D : ℝ := d+1
  let lam := D/2
  let c := fun j:ℕ=>(lam+2*(j:ℝ))/lam
  let eig := fun m:ℕ=>(2*(m:ℝ))*(2*(m:ℝ)+D-2)
  obtain ⟨r,s,F,y,p,hmem,hcover,hMono,hEval,_hy,_hTail,hyR,hSum,hp,hOrth,hPair,hW⟩ :=
    actual_even_polynomial_projection_filtration (d+1) (Nat.succ_pos d) P he
  let w := fun m:ℕ=>∑ j∈Finset.range (r+1),if 0<j ∧ j<m then c j else 0
  obtain ⟨q,hq,hNorm,hCross⟩ := manuscript_actual_centre_from_projection_strata d r F y p hyR hSum hPair hW
  have hSum' (θ:S) : (∑ i∈Finset.range (r+1),p i θ)=f P θ := by
    have hh : (∑ i∈Finset.range (r+1),p i) θ=
        ∑ i∈Finset.range (r+1),p i θ :=
      map_sum (FunLike.evalAddMonoidHom C(S,ℝ) θ) _ _
    rw [← hh,hSum,hyR]
    exact hEval θ
  have hGeom := manuscript_actual_geometric_bilinear_strata d r s hmem hcover hMono P p hp hSum' hOrth
  have hD : 0<D := by dsimp only [D]; positivity
  have hWeight (m:ℕ) (hm:m≤r) :
      D^2*w m=(D/2)*eig m-D^2*(if m=0 then 0 else 1) := by
    dsimp only [w]
    rw [finite_projection_accumulated_weight c r m hm]
    cases m with
    | zero => simp [eig]
    | succ n =>
      have hh := radial_inverse_gram_norm_sum D hD n
      have heq : D^2*(∑ j∈Finset.range n,c (j+1))=
          (D/2)*(eig (n+1)-2*D) := by
        simpa only [c,lam,eig,Nat.cast_add,Nat.cast_one] using hh
      rw [show n.succ-1=n from rfl,heq]
      rw [ite_eq_right (Nat.succ_ne_zero _),mul_one]
      ring
  have hPairQ (Q:MvPolynomial (Fin (d+1)) ℝ) :
      manuscript_actual_mixed_moment_functional d r q (f Q)=
        manuscript_actual_C1_geometric_B d (f P) (f Q) (g P) (g Q) := by
    let X : C(S,ℝ) := ⟨f Q,(compareShapeVariation_euclideanPolynomial_contDiff (d+1) Q).continuous.comp continuous_subtypeVal⟩
    have hCross' : manuscript_actual_mixed_moment_functional d r q (f Q)=
        D^2*(∑ m∈Finset.range (r+1),w m*(∫ θ:S,p m θ*f Q θ ∂σ)) :=
      hCross X
    rw [hCross']
    have hGeom' : manuscript_actual_C1_geometric_B d (f P) (f Q) (g P) (g Q)=
        ∑ m∈Finset.range (r+1),((D/2)*eig m-D^2*(if m=0 then 0 else 1))*
          (∫ θ:S,p m θ*f Q θ ∂σ) := by
      unfold manuscript_actual_C1_geometric_B
      change (↑(d+1:ℕ):ℝ)/2*(∫ θ:S,inner ℝ (g P θ) (g Q θ) ∂σ)-
        (↑(d+1:ℕ):ℝ)^2*((∫ θ:S,f P θ*f Q θ ∂σ)-
          (∫ θ:S,f P θ ∂σ)*(∫ θ:S,f Q θ ∂σ))=_
      rw [Nat.cast_succ]
      exact hGeom Q
    rw [hGeom',Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [← mul_assoc,hWeight m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))]
  obtain ⟨A,hA,hSym,_⟩ := actual_sphere_continuous_integral_product_bilinear (d+1) (Nat.succ_pos d)
  have hPair' (i j:ℕ) (hij:i<j) : A (p j) (p i)=0 := by rw [hA]; exact hPair i j hij
  have hSumF : (∑ i∈Finset.range (r+1),p i)=F := (hSum r).trans hyR
  have hSelf (m:ℕ) (hm:m≤r) : (∫ θ:S,p m θ*f P θ ∂σ)=∫ θ:S,(p m θ)^2 ∂σ := by
    have hh := orthogonal_stratum_self_pairing A hSym p r F hSumF hPair' m hm
    rw [hA,hA] at hh
    change (∫ θ:S,p m θ*F θ ∂σ)=∫ θ:S,p m θ*p m θ ∂σ at hh
    simp_rw [hEval] at hh
    simpa only [f,pow_two] using hh
  refine ⟨r,q,hq,?_,hPairQ⟩
  rw [hNorm,← (manuscript_actual_geometric_B_symm_diag d (f P) (f P) (g P) (g P)).2,←hPairQ P]
  rw [show f P=(F:S→ℝ) from funext (fun θ=>(hEval θ).symm),hCross F]
  change D^2*(∑ m∈Finset.range (r+1),w m*(∫ θ:S,(p m θ)^2 ∂σ))=
    D^2*(∑ m∈Finset.range (r+1),w m*(∫ θ:S,p m θ*F θ ∂σ))
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  rw [show (F:S→ℝ)=f P from funext hEval,hSelf m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))]

end TuranConvex
