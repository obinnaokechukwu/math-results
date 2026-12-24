module
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Polynomial.Degree.Support
import TuranConvex.ManuscriptOddLatitudeMonomialPrimitive
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Filter

open Set Polynomial
open scoped BigOperators
namespace TuranConvex

/-- Exact polynomial primitive of the odd latitude amplitude in the
p=0 branch. Uses the full finite coefficient sum of Q(1−u). -/
public theorem manuscript_odd_latitude_polynomial_primitive
    (b : ℝ) (hb : -1 < b) (Q : Polynomial ℝ) :
    ∃ R : Polynomial ℝ, R.natDegree ≤ 2*Q.natDegree ∧
      ∀ y ∈ Ioo (-1:ℝ) 1,
        HasDerivAt (fun x : ℝ => (1-x^2)^(b+1)*R.eval x)
          (y*(1-y^2)^b*Q.eval (y^2)) y := by
  classical
  let W : Polynomial ℝ := 1-X^2
  let S := Q.comp (1-X)
  let N := S.natDegree+1
  let c := fun i : ℕ => -(S.coeff i)/(2*(b+(i:ℝ)+1))
  let R := ∑ i ∈ Finset.range N, Polynomial.C (c i)*W^i
  have hW : W.natDegree ≤ 2 := (Polynomial.natDegree_sub_le _ _).trans
    (by simp only [Polynomial.natDegree_one,Polynomial.natDegree_X_pow,max_eq_right,zero_le]; exact le_rfl)
  have hS : S.natDegree ≤ Q.natDegree := by
    have hX : ((1:Polynomial ℝ)-X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (by simp only [Polynomial.natDegree_one,Polynomial.natDegree_X,max_eq_right,zero_le]; exact le_rfl)
    exact Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hX).trans_eq (Nat.mul_one _))
  refine ⟨R,?_,fun y hy => ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    have hi' : i ≤ S.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hdeg := (Polynomial.natDegree_C_mul_le (c i) (W^i)).trans (Polynomial.natDegree_pow_le_of_le i hW)
    exact hdeg.trans (by omega)
  have hw : 0 < 1-y^2 := by
    have hh := mul_pos (sub_pos.mpr hy.2) (by linarith only [hy.1] : 0<1+y)
    nlinarith only [hh]
  let f := fun i : ℕ => fun x : ℝ => c i * (1-x^2)^(b+(i:ℝ)+1)
  let g := fun i : ℕ => S.coeff i*y*(1-y^2)^(b+(i:ℝ))
  have hD (i : ℕ) (_hi : i ∈ Finset.range N) : HasDerivAt (f i) (g i) y :=
    manuscript_odd_latitude_monomial_primitive b (S.coeff i) y i hb hw
  have hSumDeriv := HasDerivAt.fun_sum hD
  have hEval (x : ℝ) : R.eval x = ∑ i ∈ Finset.range N, c i*(1-x^2)^i := by
    simp only [R,W,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X]
  have hSVal : S.eval (1-y^2)=Q.eval (y^2) := by
    rw [show S = Q.comp (1-X) from rfl,Polynomial.eval_comp,Polynomial.eval_sub,
      Polynomial.eval_one,Polynomial.eval_X]
    simp only [sub_sub_cancel]
  have hSEval : (∑ i ∈ Finset.range N, S.coeff i*(1-y^2)^i) = S.eval (1-y^2) := by
    have h := congrArg (Polynomial.eval (1-y^2)) S.as_sum_range_C_mul_X_pow
    simpa only [N,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X] using h.symm
  have hG : (∑ i ∈ Finset.range N, g i) = y*(1-y^2)^b*Q.eval (y^2) := by
    rw [← hSVal,← hSEval,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change S.coeff i*y*(1-y^2)^(b+(i:ℝ)) =
      y*(1-y^2)^b*(S.coeff i*(1-y^2)^i)
    rw [Real.rpow_add hw,Real.rpow_natCast]
    ring
  have hF : (fun x : ℝ => ∑ i ∈ Finset.range N, f i x) =ᶠ[nhds y]
      (fun x : ℝ => (1-x^2)^(b+1)*R.eval x) := by
    have hNear : Ioo (-1:ℝ) 1 ∈ nhds y := Ioo_mem_nhds hy.1 hy.2
    filter_upwards [hNear] with x hx
    have hx' : 0 < 1-x^2 := by
      have hh := mul_pos (sub_pos.mpr hx.2) (by linarith only [hx.1] : 0<1+x)
      nlinarith only [hh]
    rw [hEval,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change c i*(1-x^2)^(b+(i:ℝ)+1) = (1-x^2)^(b+1)*(c i*(1-x^2)^i)
    rw [show b+(i:ℝ)+1=(b+1)+(i:ℝ) from by ring,Real.rpow_add hx',Real.rpow_natCast]
    ring
  rw [hG] at hSumDeriv
  exact hSumDeriv.congr_of_eventuallyEq hF.symm

end TuranConvex
