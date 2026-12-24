module
import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Set Polynomial
namespace TuranConvex

/-- The original quantitative two-pole multiplicity argument on the
single *averaged* latitude polynomial. No polynomial choice in the
transverse direction is needed: its uniform modulus implies divisibility. -/
public theorem manuscript_latitude_polynomial_factor_of_two_pole_bound
    (n : ℕ) (P : Polynomial ℝ) (M : ℝ)
    (h : ∀ y ∈ Ioo (-1:ℝ) 1, |P.eval y| ≤ M*(1-y^2)^n) :
    ∃ Q : Polynomial ℝ, P=(1-X^2)^n*Q := by
  induction n generalizing P with
  | zero => exact ⟨P,by rw [pow_zero,one_mul]⟩
  | succ k ih =>
    let B : Set ℝ := {y | |P.eval y| ≤ M*(1-y^2)^(k+1)}
    have hleft : Continuous (fun y : ℝ => |P.eval y|) := P.continuous.abs
    have hright : Continuous (fun y : ℝ => M*(1-y^2)^(k+1)) :=
      continuous_const.mul ((continuous_const.sub (continuous_id.pow 2)).pow _)
    have hB : IsClosed B := isClosed_le hleft hright
    have hSub : Icc (-1:ℝ) 1 ⊆ B := by
      rw [← closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)]
      exact closure_minimal (fun _ hy => h _ hy) hB
    have hRoot1 : P.eval 1 = 0 := by
      have hh := hSub (show (1:ℝ) ∈ Icc (-1) 1 from ⟨by norm_num,le_rfl⟩)
      change |P.eval 1| ≤ M*(1-(1:ℝ)^2)^(k+1) at hh
      rw [one_pow,sub_self,zero_pow (Nat.succ_ne_zero k),mul_zero] at hh
      exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
    have hRoot2 : P.eval (-1) = 0 := by
      have hh := hSub (show (-1:ℝ) ∈ Icc (-1) 1 from ⟨le_rfl,by norm_num⟩)
      change |P.eval (-1)| ≤ M*(1-(-1:ℝ)^2)^(k+1) at hh
      rw [show (1-(-1:ℝ)^2)=0 from by norm_num,
        zero_pow (Nat.succ_ne_zero k),mul_zero] at hh
      exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
    obtain ⟨R,hR⟩ := Polynomial.dvd_iff_isRoot.mpr (show IsRoot P (1:ℝ) from hRoot1)
    have hEval := congrArg (Polynomial.eval (-1:ℝ)) hR
    simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,hRoot2] at hEval
    have hRootR : R.eval (-1) = 0 := by linarith only [hEval]
    obtain ⟨S,hS⟩ := Polynomial.dvd_iff_isRoot.mpr (show IsRoot R (-1:ℝ) from hRootR)
    let T := -S
    have hT : P=(1-X^2)*T := by
      rw [hR,hS]
      dsimp only [T]
      simp only [Polynomial.C_1,Polynomial.C_neg]
      ring
    have hBound (y : ℝ) (hy : y ∈ Ioo (-1:ℝ) 1) :
        |T.eval y| ≤ M*(1-y^2)^k := by
      have hy' : 0 < 1-y^2 := by
        have hh := mul_pos (sub_pos.mpr hy.2) (by linarith only [hy.1] : 0<1+y)
        nlinarith only [hh]
      have hh := h y hy
      rw [hT,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_one,
        Polynomial.eval_pow,Polynomial.eval_X,abs_mul,abs_of_pos hy',pow_succ] at hh
      apply le_of_mul_le_mul_left _ hy'
      calc
        _ ≤ M*((1-y^2)^k*(1-y^2)) := hh
        _ = (1-y^2)*(M*(1-y^2)^k) := by ring
    obtain ⟨Q,hQ⟩ := ih T hBound
    refine ⟨Q,?_⟩
    rw [hT,hQ,pow_succ]
    ring

end TuranConvex
