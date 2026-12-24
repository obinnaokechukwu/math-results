module
public import TuranConvex.ActualCasimirPolynomialWedgeSum
public import TuranConvex.ActualPolynomialMonomialCasimirFormula
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Finsupp.Basic

open scoped BigOperators

namespace TuranConvex

/-- The genuine second rotational derivative summed over the ordered
coordinate planes is a polynomial. Its sphere value is the exact
monomial Casimir formula summed over the actual support of P. -/
public theorem actual_casimir_polynomial_eval
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hx:‖x‖=1) :
    let M := fun p:Fin d→ℕ=>∏ k:Fin d,(x k)^(p k)
    let Deg := fun a:Fin d→₀ ℕ=>∑ i:Fin d,(a i:ℝ)
    MvPolynomial.eval x.ofLp (actual_casimir_polynomial d P)=
      ∑ a∈P.support,P.coeff a*(Deg a*(Deg a+(d:ℝ)-2)*M (fun k=>a k)-
          (∑ i:Fin d,(a i:ℝ)*((a i:ℝ)-1)*M (Function.update (fun k=>a k) i (a i-2)))) := by
  classical
  intro M Deg
  let W (i j:Fin d) : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun p=>actual_polynomial_wedge d i j p x
      map_add' := fun p q=>(actual_polynomial_wedge_linearity d i j p q 0 x).1
      map_smul' := by
        intro a p
        change actual_polynomial_wedge d i j (a•p) x=a*actual_polynomial_wedge d i j p x
        rw [MvPolynomial.smul_eq_C_mul]
        exact (actual_polynomial_wedge_linearity d i j p p a x).2.2 }
  let R := fun a:Fin d→₀ ℕ=>fun i j:Fin d=>
    actual_monomial_rotation_polynomial d (fun k=>a k) i j
  have hW (i j:Fin d) :
      actual_polynomial_wedge d i j (actual_rotation_polynomial d i j P) x=
        ∑ a∈P.support,P.coeff a*W i j (R a i j) := by
    change W i j (actual_rotation_polynomial d i j P)=_
    rw [actual_rotation_polynomial,map_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact (actual_polynomial_wedge_linearity d i j (R a i j) (R a i j) (P.coeff a) x).2.2
  have hSum : (∑ i:Fin d,∑ j∈Finset.univ.erase i,
      actual_polynomial_wedge d i j (actual_rotation_polynomial d i j P) x)=
      ∑ a∈P.support,P.coeff a*(∑ i:Fin d,∑ j∈Finset.univ.erase i,W i j (R a i j)) := by
    calc
      _ = ∑ i:Fin d,∑ j∈Finset.univ.erase i,∑ a∈P.support,P.coeff a*W i j (R a i j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j hj
        exact hW i j
      _ = ∑ i:Fin d,∑ a∈P.support,∑ j∈Finset.univ.erase i,
          P.coeff a*W i j (R a i j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = ∑ a∈P.support,∑ i:Fin d,∑ j∈Finset.univ.erase i,
          P.coeff a*W i j (R a i j) := by rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        simp_rw [Finset.mul_sum]
  rw [actual_casimir_polynomial_wedge_sum,hSum]
  have hDistribute : -(∑ a∈P.support,P.coeff a*(∑ i:Fin d,∑ j∈Finset.univ.erase i,W i j (R a i j)))/2 =
      ∑ a∈P.support,P.coeff a*(-(∑ i:Fin d,∑ j∈Finset.univ.erase i,W i j (R a i j))/2) := by
    rw [← Finset.sum_neg_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hDistribute]
  apply Finset.sum_congr rfl
  intro a _
  have hMono := actual_polynomial_monomial_casimir_formula d (fun k=>a k) x hx
  change -(∑ i:Fin d,∑ j∈Finset.univ.erase i,W i j (R a i j))/2=
    Deg a*(Deg a+(d:ℝ)-2)*M (fun k=>a k)-
        (∑ i:Fin d,(a i:ℝ)*((a i:ℝ)-1)*M (Function.update (fun k=>a k) i (a i-2))) at hMono
  rw [hMono]

end TuranConvex
