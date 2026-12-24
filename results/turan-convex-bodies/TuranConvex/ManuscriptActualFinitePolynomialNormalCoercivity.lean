module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TuranConvex.ManuscriptActualPolynomialNormalSmooth
import TuranConvex.ManuscriptActualPolynomialNormalTangentRows
import TuranConvex.ManuscriptFiniteNormalOperatorUniformCoercivity
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.Compact

open Set Metric
open scoped BigOperators ContDiff

namespace TuranConvex

/-- On one actual signed parameter interval, the full finite
polynomial normal map has its own true derivative preserving every
tangent space and uniformly coercive there. The fixed operator
bounds come from actual polynomial smoothness on the compact sphere. -/
public theorem manuscript_actual_finite_polynomial_normal_coercivity
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let Y := fun j (x : E) => p j x • x+G j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • Y j x
    ∃ δ>0, ∀ s : ℝ, |s|<δ → ∀ θ : E, ‖θ‖=1 →
      let A := ContinuousLinearMap.id ℝ E+
        ∑ j : Fin m, s^(j.val+1) • fderiv ℝ (Y j) θ
      HasFDerivAt (X s) A θ ∧
      (∀ v, inner ℝ θ v=0 → inner ℝ θ (A v)=0) ∧
      ∀ v : E, (1/2)*‖v‖^2≤ inner ℝ v (A v) := by
  classical
  intro E p G Y X
  let S := sphere (0:E) 1
  let idE := ContinuousLinearMap.id ℝ E
  let X₁ := fun j (x : E) => (1+p j x) • x+G j x
  have hSubtract (j : Fin m) : X₁ j-(id : E → E)=Y j := by
    funext x
    change (1+p j x) • x+G j x-x=p j x • x+G j x
    rw [add_smul,one_smul,add_assoc,add_comm x,add_sub_cancel_right]
  have hY (j : Fin m) : ContDiff ℝ 1 (Y j) := by
    have h₁ : ContDiff ℝ 1 (X₁ j) := by
      simpa only [X₁,p,G,one_mul,one_smul] using
        manuscript_actual_polynomial_normal_smooth (d+1) (P j) 1 1
    rw [← hSubtract]
    exact ContDiff.sub h₁ contDiff_id
  have hYd (j : Fin m) (x : E) : HasFDerivAt (Y j) (fderiv ℝ (Y j) x) x :=
    ((hY j).differentiable one_ne_zero x).hasFDerivAt
  have hTC (j : Fin m) (x : E) (hx : ‖x‖=1)
      (v : E) (hv : inner ℝ x v=0) : inner ℝ x (fderiv ℝ (Y j) x v)=0 := by
    have hj : HasFDerivAt (X₁ j) (fderiv ℝ (X₁ j) x) x := by
      have hS : ContDiff ℝ 1 (X₁ j) := by
        simpa only [X₁,p,G,one_mul,one_smul] using
          manuscript_actual_polynomial_normal_smooth (d+1) (P j) 1 1
      exact (hS.differentiable one_ne_zero x).hasFDerivAt
    have he := (hj.sub (hasFDerivAt_id x))
    change HasFDerivAt (X₁ j-(id : E → E)) (fderiv ℝ (X₁ j) x-idE) x at he
    rw [hSubtract] at he
    rw [he.fderiv]
    have hh : inner ℝ x (fderiv ℝ (X₁ j) x v)=0 := by
      simpa only [X₁,p,G,one_mul,one_smul] using
        (manuscript_actual_polynomial_normal_tangent_rows (d+1) (P j) 1 x hx).2 v hv
    change inner ℝ x (fderiv ℝ (X₁ j) x v-v)=0
    rw [inner_sub_right,hh,hv,sub_self]
  let e : E := EuclideanSpace.basisFun (Fin (d+1)) ℝ 0
  have hE : ‖e‖=1 := (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0
  have hBound (j : Fin m) : ∃ b : ℝ, 0≤b ∧ ∀ x : S, ‖fderiv ℝ (Y j) x.val‖≤b := by
    have hC : Continuous (fun x : E => ‖fderiv ℝ (Y j) x‖) :=
      ((hY j).fderiv_right (show (0:ℕ∞ω)+1≤1 by simp)).continuous.norm
    obtain ⟨u,hu,hmax⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn
      (show S.Nonempty from ⟨e,mem_sphere_zero_iff_norm.mpr hE⟩) hC.continuousOn
    exact ⟨_,norm_nonneg _,fun x => hmax x.property⟩
  choose B hB hLB using hBound
  obtain ⟨δ,hδ,hCoer⟩ := manuscript_finite_normal_operator_uniform_coercivity
    m (fun j (x : S) => fderiv ℝ (Y j) x.val) B hB hLB
  refine ⟨δ,hδ,?_⟩
  intro s hs θ hθ A
  have hSum (u : Finset (Fin m)) : HasFDerivAt
      (fun x : E => ∑ j ∈ u, s^(j.val+1) • Y j x)
      (∑ j ∈ u, s^(j.val+1) • fderiv ℝ (Y j) θ) θ := by
    induction u using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (hasFDerivAt_const (x := θ) (0:E))
    | @insert j u hj hp =>
      let F : E → E := s^(j.val+1) • Y j
      let G' : E → E := fun x => ∑ k ∈ u, s^(k.val+1) • Y k x
      let DF : E →L[ℝ] E := s^(j.val+1) • fderiv ℝ (Y j) θ
      let DG : E →L[ℝ] E := ∑ k ∈ u, s^(k.val+1) • fderiv ℝ (Y k) θ
      have hF : HasFDerivAt F DF θ := (hYd j θ).const_smul (s^(j.val+1))
      have hG : HasFDerivAt G' DG θ := hp
      have hFun : (fun x : E => ∑ k ∈ insert j u, s^(k.val+1) • Y k x) =
          F+G' := by
        funext x
        change (∑ k ∈ insert j u, s^(k.val+1) • Y k x) =
          s^(j.val+1) • Y j x + ∑ k ∈ u, s^(k.val+1) • Y k x
        exact Finset.sum_insert hj
      have hOp : (∑ k ∈ insert j u, s^(k.val+1) • fderiv ℝ (Y k) θ) =
          DF+DG := Finset.sum_insert hj
      rw [hFun,hOp]
      exact HasFDerivAt.add hF hG
  have hAX : HasFDerivAt (X s) A θ := (hasFDerivAt_id θ).add (hSum Finset.univ)
  let w : S := ⟨θ,mem_sphere_zero_iff_norm.mpr hθ⟩
  refine ⟨hAX,?_,fun v => (hCoer s hs w v).2⟩
  intro v hv
  have hS : (∑ j : Fin m, s^(j.val+1) • fderiv ℝ (Y j) θ) v =
      ∑ j : Fin m, s^(j.val+1) • fderiv ℝ (Y j) θ v :=
    map_sum (ContinuousLinearMap.apply ℝ E v) _ _
  change inner ℝ θ (v+(∑ j : Fin m, s^(j.val+1) • fderiv ℝ (Y j) θ) v)=0
  rw [hS,inner_add_right,hv,zero_add,inner_sum]
  exact Finset.sum_eq_zero (fun j _ => by rw [real_inner_smul_right,hTC j θ hθ v hv,mul_zero])

end TuranConvex
