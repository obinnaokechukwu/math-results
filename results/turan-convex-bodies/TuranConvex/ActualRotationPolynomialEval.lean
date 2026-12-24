module
public import TuranConvex.ActualPolynomialWedgeLinearity
public import TuranConvex.ActualPolynomialMonomialRotationFormula
import Mathlib.Algebra.BigOperators.Finsupp.Basic

open scoped BigOperators

namespace TuranConvex

@[expose] public noncomputable def actual_monomial_rotation_polynomial
    (d : ℕ) (a : Fin d→ℕ) (i j : Fin d) : MvPolynomial (Fin d) ℝ :=
  let T := fun (p:Fin d→ℕ) (k l:Fin d)=>
    let b := Function.update p k (p k-1)
    Function.update b l (b l+1)
  let M := fun p:Fin d→ℕ=>MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm p) (1:ℝ)
  MvPolynomial.C (a i:ℝ)*M (T a i j)-MvPolynomial.C (a j:ℝ)*M (T a j i)

@[expose] public noncomputable def actual_rotation_polynomial
    (d : ℕ) (i j : Fin d) (P : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ a∈P.support,MvPolynomial.C (P.coeff a)*actual_monomial_rotation_polynomial d (fun k=>a k) i j

/-- The true angular derivative of every actual ambient polynomial is
represented by an actual polynomial, using the exact monomial action.
The finite coefficient sum will also carry its second rotation. -/
public theorem actual_rotation_polynomial_eval
    (d : ℕ) (i j : Fin d) (hij:i≠j) (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval x.ofLp (actual_rotation_polynomial d i j P) =
      actual_polynomial_wedge d i j P x := by
  classical
  let W : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun p=>actual_polynomial_wedge d i j p x
      map_add' := fun p q=>(actual_polynomial_wedge_linearity d i j p q 0 x).1
      map_smul' := by
        intro a p
        change actual_polynomial_wedge d i j (a•p) x=a*actual_polynomial_wedge d i j p x
        rw [MvPolynomial.smul_eq_C_mul]
        exact (actual_polynomial_wedge_linearity d i j p p a x).2.2 }
  let mono := fun p:Fin d→ℕ=>MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm p) (1:ℝ)
  have hMono (p:Fin d→ℕ) : MvPolynomial.eval x.ofLp (mono p)=∏ k:Fin d,(x k)^(p k) := by
    dsimp only [mono]
    rw [MvPolynomial.eval_monomial,one_mul,Finsupp.prod_fintype]
    · apply Finset.prod_congr rfl
      intro k _
      rfl
    · intro k
      exact pow_zero _
  have hRot (p:Fin d→ℕ) :
      MvPolynomial.eval x.ofLp (actual_monomial_rotation_polynomial d p i j)=W (mono p) := by
    dsimp only [actual_monomial_rotation_polynomial]
    rw [map_sub,map_mul,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_C,hMono,hMono]
    exact (actual_polynomial_monomial_rotation_formula d p i j hij x).symm
  have hP : P=∑ a∈P.support,MvPolynomial.C (P.coeff a)*mono (fun k=>a k) := by
    conv_lhs => rw [P.as_sum]
    apply Finset.sum_congr rfl
    intro a _
    have ha : Finsupp.equivFunOnFinite.symm (fun k:Fin d=>a k)=a := by ext k; rfl
    dsimp only [mono]
    rw [ha,MvPolynomial.C_mul_monomial,mul_one]
  change MvPolynomial.eval x.ofLp (actual_rotation_polynomial d i j P)=W P
  calc
    _ = ∑ a∈P.support,(P.coeff a)*W (mono (fun k=>a k)) := by
      rw [actual_rotation_polynomial,map_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [map_mul,MvPolynomial.eval_C,hRot]
    _ = W P := by
      conv_rhs => rw [hP,map_sum]
      apply Finset.sum_congr rfl
      intro a _
      exact ((actual_polynomial_wedge_linearity d i j (mono (fun k=>a k)) (mono (fun k=>a k))
        (P.coeff a) x).2.2).symm

end TuranConvex
