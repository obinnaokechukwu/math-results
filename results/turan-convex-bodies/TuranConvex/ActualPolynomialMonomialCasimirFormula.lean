module
public import TuranConvex.ActualPolynomialMonomialRotationFormula
public import TuranConvex.ActualPolynomialWedgeLinearity
public import TuranConvex.FiniteRotationDoubleMonomialTransfer
public import TuranConvex.FiniteRotationCasimirSphereContraction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace TuranConvex

/-- Actual rotation Casimir applied to an ambient monomial restricted to
the unit sphere. The second wedge of its genuine first rotated polynomial
gives the exact top-degree eigenvalue l(l+d−2) minus the literal
lower-degree monomials. -/
public theorem actual_polynomial_monomial_casimir_formula
    (d : ℕ) (a : Fin d→ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (hx:‖x‖=1) :
    let _E := EuclideanSpace ℝ (Fin d)
    let T := fun (p:Fin d→ℕ) (i j:Fin d)=>
      let b := Function.update p i (p i-1)
      Function.update b j (b j+1)
    let M := fun p:Fin d→ℕ=>∏ k:Fin d,(x k)^(p k)
    let mono := fun p:Fin d→ℕ =>
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm p) (1:ℝ)
    let Rot := fun i j:Fin d=>(MvPolynomial.C (a i:ℝ)*mono (T a i j)-
      MvPolynomial.C (a j:ℝ)*mono (T a j i))
    let lhs : ℝ := -(∑ i:Fin d,∑ j∈Finset.univ.erase i,actual_polynomial_wedge d i j (Rot i j) x)/2
    let deg : ℝ := ∑ i:Fin d,(a i:ℝ)
    let lower : ℝ := ∑ i:Fin d,(a i:ℝ)*((a i:ℝ)-1)*M (Function.update a i (a i-2))
    lhs = deg*(deg+(d:ℝ)-2)*M a - lower := by
  classical
  intro _E T M mono Rot lhs deg lower
  dsimp only [lhs,deg,lower]
  let A := fun i:Fin d=>(a i:ℝ)*((a i:ℝ)-1)*M (Function.update a i (a i-2))
  have hW (p:Fin d→ℕ) (i j:Fin d) (hij:i≠j) :
      actual_polynomial_wedge d i j (mono p) x =
        (p i:ℝ)*M (T p i j)-(p j:ℝ)*M (T p j i) :=
    actual_polynomial_monomial_rotation_formula d p i j hij x
  have hDouble (i j:Fin d) (hij:i≠j) :
      actual_polynomial_wedge d i j (Rot i j) x =
      A i*x j^2+A j*x i^2-(2*(a i:ℝ)*(a j:ℝ)+(a i:ℝ)+(a j:ℝ))*M a := by
    have hSub := (actual_polynomial_wedge_linearity d i j
      (MvPolynomial.C (a i:ℝ)*mono (T a i j)) (MvPolynomial.C (a j:ℝ)*mono (T a j i)) 0 x).2.1
    have hMi := (actual_polynomial_wedge_linearity d i j
      (mono (T a i j)) (mono (T a i j)) (a i:ℝ) x).2.2
    have hMj := (actual_polynomial_wedge_linearity d i j
      (mono (T a j i)) (mono (T a j i)) (a j:ℝ) x).2.2
    dsimp only [Rot]
    rw [hSub,hMi,hMj,hW _ _ _ hij,hW _ _ _ hij]
    exact finite_rotation_double_monomial_transfer d a (fun k=>x k) i j hij
  have hUnit : (∑ i:Fin d,(x i)^2)=1 := by
    have hh := real_inner_self_eq_norm_sq x
    rw [PiLp.inner_apply,hx,one_pow] at hh
    simpa only [Real.inner_apply,pow_two] using hh
  have hDiag (i:Fin d) : A i*x i^2=(a i:ℝ)*((a i:ℝ)-1)*M a := by
    by_cases hi:a i<2
    · have hor : a i=0 ∨ a i=1 := by omega
      rcases hor with h|h <;> simp [A,h]
    · have htwo : 2≤a i := Nat.le_of_not_gt hi
      let u := Function.update a i (a i-2)
      have hMon : M u*x i^2=M a := by
        have hErase : (∏ k∈Finset.univ.erase i,(x k)^(u k))=
            ∏ k∈Finset.univ.erase i,(x k)^(a k) := by
          apply Finset.prod_congr rfl
          intro k hk
          rw [show u k=a k from Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _]
        calc
          _ = ((∏ k∈Finset.univ.erase i,(x k)^(u k))*(x i)^(u i))*x i^2 := by
            rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
          _ = (∏ k∈Finset.univ.erase i,(x k)^(a k))*(x i)^(a i) := by
            rw [hErase,show u i=a i-2 from Function.update_self _ _ _,mul_assoc,←pow_add,Nat.sub_add_cancel htwo]
          _ = _ := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
      change (a i:ℝ)*((a i:ℝ)-1)*M u*x i^2=(a i:ℝ)*((a i:ℝ)-1)*M a
      rw [mul_assoc,hMon]
  have hSum : (∑ i:Fin d,∑ j∈Finset.univ.erase i,actual_polynomial_wedge d i j (Rot i j) x)=
    2*((∑ i:Fin d,A i)-
      (∑ i:Fin d,(a i:ℝ))*((∑ i:Fin d,(a i:ℝ))+(d:ℝ)-2)*M a) := by
    calc
      _ = ∑ i:Fin d,∑ j∈Finset.univ.erase i,(A i*x j^2+A j*x i^2-
        (2*(a i:ℝ)*(a j:ℝ)+(a i:ℝ)+(a j:ℝ))*M a) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j hj
        exact hDouble i j (Finset.ne_of_mem_erase hj).symm
      _ = _ := finite_rotation_casimir_sphere_contraction d (fun k=>(a k:ℝ)) (fun k=>x k) A (M a) hUnit hDiag
  rw [hSum]
  change -(2*((∑ i:Fin d,A i)-(∑ i:Fin d,(a i:ℝ))*((∑ i:Fin d,(a i:ℝ))+(d:ℝ)-2)*M a))/2=
    (∑ i:Fin d,(a i:ℝ))*((∑ i:Fin d,(a i:ℝ))+(d:ℝ)-2)*M a-(∑ i:Fin d,A i)
  ring

end TuranConvex
