module
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Polynomial
open scoped BigOperators
namespace TuranConvex

/-- The literal even part of any axial polynomial is a polynomial
in the shifted ball latitude 1−y². The degree bound is independent
of the selected observer or the complex Fourier frequency. -/
public theorem manuscript_axial_even_part_shifted_polynomial
    (P : Polynomial ℝ) (N : ℕ) (hP : P.natDegree≤2*N) :
    ∃ R : Polynomial ℝ, R.natDegree≤N ∧
      ∀ y : ℝ, R.eval (1-y^2)=(P.eval y+P.eval (-y))/2 := by
  let n := 2*N+1
  let W : Polynomial ℝ := 1-X
  let g := fun i : ℕ => if i%2=0 then
    Polynomial.C (P.coeff i)*W^(i/2) else 0
  let R := ∑ i∈Finset.range n,g i
  have hW : W.natDegree≤1 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (by simp only [Polynomial.natDegree_one,Polynomial.natDegree_X,max_eq_right,zero_le]; exact le_rfl)
  refine ⟨R,?_,fun y => ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    have hi' : i≤2*N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    by_cases h : i%2=0
    · simp only [g,ite_eq_left h]
      exact ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le_of_le _ hW)).trans (by omega)
    · simp only [g,ite_eq_right h,Polynomial.natDegree_zero,zero_le]
  · have hExp (x : ℝ) : P.eval x = ∑ i∈Finset.range n,P.coeff i*x^i := by
      have h := congrArg (Polynomial.eval x)
        (P.as_sum_range_C_mul_X_pow' (show P.natDegree<n from Nat.lt_succ_of_le hP))
      simpa only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
        Polynomial.eval_pow,Polynomial.eval_X] using h
    rw [hExp y,hExp (-y)]
    rw [show R=∑ i∈Finset.range n,g i from rfl,Polynomial.eval_finsetSum]
    change (∑ i∈Finset.range n,(g i).eval (1-y^2)) =
      ((∑ i∈Finset.range n,P.coeff i*y^i)+∑ i∈Finset.range n,P.coeff i*(-y)^i)/2
    rw [← Finset.sum_add_distrib,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i%2=0
    · have h2 : i=2*(i/2) := by omega
      simp only [g,ite_eq_left hi,Polynomial.eval_mul,Polynomial.eval_C,
        Polynomial.eval_pow,W,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X,
        sub_sub_cancel]
      have hPow : (y^2)^(i/2)=y^i := by rw [←pow_mul,←h2]
      have hNeg : (-y)^i=y^i := by
        calc
          _ = (-y)^(2*(i/2)) := congrArg (fun j : ℕ => (-y)^j) h2
          _ = y^(2*(i/2)) := by rw [pow_mul,pow_mul,neg_sq]
          _ = _ := congrArg (fun j : ℕ => y^j) h2.symm
      rw [hPow,hNeg]
      ring
    · have h2 : i=2*(i/2)+1 := by omega
      have hNeg : (-y)^i=-(y^i) := by
        calc
          _ = (-y)^(2*(i/2)+1) := congrArg (fun j : ℕ => (-y)^j) h2
          _ = -(y^(2*(i/2)+1)) := by
            have hEven : (-y)^(2*(i/2))=y^(2*(i/2)) := by
              rw [pow_mul (-y) 2 (i/2),pow_mul y 2 (i/2),neg_sq]
            rw [pow_succ (-y) (2*(i/2)),pow_succ y (2*(i/2)),hEven,mul_neg]
          _ = _ := congrArg (fun j : ℕ => -(y^j)) h2.symm
      rw [show g i=0 from ite_eq_right hi,Polynomial.eval_zero,hNeg]
      ring

end TuranConvex
