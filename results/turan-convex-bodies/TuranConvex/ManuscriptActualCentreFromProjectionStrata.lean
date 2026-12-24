module
public import TuranConvex.ManuscriptActualCentreFromOrthogonalAngularTails
public import TuranConvex.WeightedOrthogonalProjectionTailPairings
public import TuranConvex.FiniteProjectionTailEqSum
public import TuranConvex.ActualSphereContinuousIntegralProductBilinear
import Mathlib.Algebra.BigOperators.Fin

open MeasureTheory Set Metric
open scoped ENNReal BigOperators

namespace TuranConvex

/-- Real spectral norm and mixed moment functional of the same actual
centre, expressed in the finite orthogonal polynomial strata. The
literal projection theorem pays all premises; no geometric Q assumed. -/
public theorem manuscript_actual_centre_from_projection_strata
    (d r : ℕ)
    (f : C(sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1,ℝ))
    (y p : ℕ→C(sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1,ℝ))
    (hR : y r=f)
    (hSum : ∀ n,(∑ i∈Finset.range (n+1),p i)=y n)
    (hOrth : let E := EuclideanSpace ℝ (Fin (d+1))
      let S := sphere (0:E) 1
      let μ : Measure E := volume
      let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
      ∀ i j,i<j→(∫ θ:S,p j θ*p i θ ∂σ)=0)
    (hTail : let E := EuclideanSpace ℝ (Fin (d+1))
      let S := sphere (0:E) 1
      let μ : Measure E := volume
      let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
      ∀ j k,k≤j→∀ ω:S,(∫ θ:S,(f θ-y j θ)*(inner ℝ θ.val ω.val)^(2*k) ∂σ)=0) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let B := closedBall (0:E) 1
    let b := μ.real B
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let D : ℝ := d+1
    let lam := D/2
    let c := fun j:ℕ=>(lam+2*(j:ℝ))/lam
    let w := fun m:ℕ=>∑ j∈Finset.range (r+1),if 0<j ∧ j<m then c j else 0
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0,by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let κ := b*((2*Real.pi)^(d+1))⁻¹
    ∃ q : S→Fin (r+1)→ℝ, (∀ k,Continuous (fun θ=>q θ k)) ∧
      let P := fun (θ:S) (t:ℝ)=>Complex.ofReal b⁻¹*
        compareShapeVariation_manuscriptLiteralFourier
          (manuscriptBallPolynomialDensity (d+1) r (q θ)) (t • (e:E))
      (∫ θ:S,κ*(∫ ξ:E,‖P θ ‖ξ‖‖^2 ∂μ) ∂σ)=
        D^2*(∑ m∈Finset.range (r+1),w m*(∫ θ:S,(p m θ)^2 ∂σ)) ∧
      ∀ g:C(S,ℝ), manuscript_actual_mixed_moment_functional d r q g =
        D^2*(∑ m∈Finset.range (r+1),w m*(∫ θ:S,p m θ*g θ ∂σ)) := by
  classical
  intro E S μ B b σ D lam c w e κ
  let T := fun j:ℕ=>if j=0 then (0:C(S,ℝ)) else f-y j
  have hT (j:ℕ) (hj:j≤r) :
      T j=(if j=0 then 0 else ∑ m∈Finset.range (r+1),if j<m then p m else 0) := by
    dsimp only [T]
    rw [finite_projection_tail_eq_sum y p hSum r j hj,hR]
  let α := fun (θ:S) (j:Fin (r+1))=>T j.val θ
  have hα (j:Fin (r+1)) : Continuous (fun θ=>α θ j) := (T j.val).continuous
  have hα0 (θ:S) : α θ 0=0 := by simp [α,T]
  have hA (j k:Fin (r+1)) (hkj:k≤j) (ω:S) :
      (∫ θ:S,α θ j*(inner ℝ θ.val ω.val)^(2*k.val) ∂σ)=0 := by
    by_cases hj:j.val=0
    · have hj0 : j=0 := Fin.ext hj
      subst j
      simp [α,T]
      exact integral_zero S ℝ
    · simp only [α,T,ite_eq_right hj,sub_apply]
      exact hTail j.val k.val hkj ω
  obtain ⟨q,hq,hNorm,hCross⟩ :=
    manuscript_actual_centre_from_orthogonal_angular_tails d r α hα hα0 hA
  obtain ⟨A,hA',hSym,_⟩ := actual_sphere_continuous_integral_product_bilinear (d+1) (Nat.succ_pos d)
  have hPair (i j:ℕ) (hij:i<j) : A (p j) (p i)=0 := by
    rw [hA']
    exact hOrth i j hij
  let n := fun j:Fin (r+1)=>lam/(lam+2*(j.val:ℝ))
  have hc (j:Fin (r+1)) : (n j)⁻¹=c j.val := by
    dsimp only [n,c]
    exact inv_div _ _
  have hNT (g:C(S,ℝ)) (j:Fin (r+1)) :
      (∫ θ:S,α θ j*g θ ∂σ)/n j=c j.val*A (T j.val) g := by
    rw [div_eq_mul_inv,hc,hA']
    exact mul_comm _ _
  have hNN (j:Fin (r+1)) :
      (∫ θ:S,(α θ j)^2 ∂σ)/n j=c j.val*A (T j.val) (T j.val) := by
    rw [div_eq_mul_inv,hc,hA']
    simp only [pow_two,α]
    exact mul_comm _ _
  have hBpair (g:C(S,ℝ)) :
      (∑ j:Fin (r+1),c j.val*A (T j.val) g)=∑ m∈Finset.range (r+1),w m*A (p m) g := by
    rw [Fin.sum_univ_eq_sum_range (fun j:ℕ=>c j*A (T j) g)]
    have h := (weighted_orthogonal_projection_tail_pairings A hSym p r c g hPair).1
    change (∑ j∈Finset.range (r+1),c j*A (T j) g)=_
    calc
      _ = ∑ j∈Finset.range (r+1),c j*A (if j=0 then 0 else
        ∑ m∈Finset.range (r+1),if j<m then p m else 0) g := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hT j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
      _ = _ := h
  have hBnorm :
      (∑ j:Fin (r+1),c j.val*A (T j.val) (T j.val))=
        ∑ m∈Finset.range (r+1),w m*A (p m) (p m) := by
    rw [Fin.sum_univ_eq_sum_range (fun j:ℕ=>c j*A (T j) (T j))]
    have h := (weighted_orthogonal_projection_tail_pairings A hSym p r c f hPair).2
    change (∑ j∈Finset.range (r+1),c j*A (T j) (T j))=_
    calc
      _ = ∑ j∈Finset.range (r+1),c j*A (if j=0 then 0 else
        ∑ m∈Finset.range (r+1),if j<m then p m else 0)
        (if j=0 then 0 else ∑ m∈Finset.range (r+1),if j<m then p m else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hT j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
      _ = _ := h
  refine ⟨q,hq,?_,?_⟩
  · rw [hNorm]
    change D^2*(∑ j:Fin (r+1),(∫ θ:S,(α θ j)^2 ∂σ)/n j)=_
    simp_rw [hNN,hBnorm,hA',pow_two]
    rfl
  · intro g
    rw [hCross g g.continuous]
    change D^2*(∑ j:Fin (r+1),(∫ θ:S,α θ j*g θ ∂σ)/n j)=_
    simp_rw [hNT,hBpair,hA']
    rfl

end TuranConvex
