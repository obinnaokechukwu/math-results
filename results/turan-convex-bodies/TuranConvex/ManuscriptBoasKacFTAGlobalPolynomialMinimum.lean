module
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Polynomial Set
open scoped BigOperators

namespace TuranConvex

public theorem manuscript_complex_polynomial_leading_term_lower_bound
    (p : ℂ[X]) (hn : 0 < p.natDegree) (z : ℂ) (hz : 1 ≤ ‖z‖) :
    let n := p.natDegree
    let A := ∑ j ∈ Finset.range n, ‖p.coeff j‖
    (‖p.leadingCoeff‖ * ‖z‖ - A) * ‖z‖^(n-1) ≤ ‖p.eval z‖ := by
  let n := p.natDegree
  let A := ∑ j ∈ Finset.range n, ‖p.coeff j‖
  let T := ∑ j ∈ Finset.range n, p.coeff j * z^j
  have hEval : p.eval z = T + p.leadingCoeff * z^n := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]
  have hTail : ‖T‖ ≤ A * ‖z‖^(n-1) := calc
    _ ≤ ∑ j ∈ Finset.range n, ‖p.coeff j * z^j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range n, ‖p.coeff j‖ * ‖z‖^(n-1) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hz (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)))
        (norm_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm
  have hLead : ‖p.leadingCoeff‖ * ‖z‖^n ≤ ‖p.eval z‖ + A * ‖z‖^(n-1) := by
    have hSub : p.eval z - T = p.leadingCoeff * z^n := by rw [hEval]; ring
    rw [← norm_pow, ← norm_mul, ← hSub]
    exact (norm_sub_le _ _).trans (add_le_add_right hTail ‖p.eval z‖)
  have hPower : ‖z‖^n = ‖z‖^(n-1) * ‖z‖ := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ n from hn)]
    exact pow_succ _ _
  calc
    _ = ‖p.leadingCoeff‖ * ‖z‖^n - A * ‖z‖^(n-1) := by rw [hPower]; ring
    _ ≤ _ := by linarith only [hLead]

public theorem manuscript_complex_polynomial_norm_attains_global_minimum
    (p : ℂ[X]) (hn : 0 < p.natDegree) :
    ∃ z : ℂ, ∀ w : ℂ, ‖p.eval z‖ ≤ ‖p.eval w‖ := by
  let n := p.natDegree
  let A := ∑ j ∈ Finset.range n, ‖p.coeff j‖
  let C := ‖p.leadingCoeff‖
  have hp : p ≠ 0 := fun h => by rw [h,natDegree_zero] at hn; exact (lt_irrefl _ hn)
  have hC : 0 < C := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  let R := max 1 ((A + ‖p.eval 0‖ + 1) / C)
  have hR : 1 ≤ R := le_max_left _ _
  have hOutside (z : ℂ) (hz : R < ‖z‖) : ‖p.eval 0‖ < ‖p.eval z‖ := by
    have hRat : (A + ‖p.eval 0‖ + 1) / C < ‖z‖ := (le_max_right _ _).trans_lt hz
    have hh : A + ‖p.eval 0‖ + 1 < C * ‖z‖ := by
      rw [mul_comm]
      exact (div_lt_iff₀ hC).mp hRat
    have hsmall : ‖p.eval 0‖ < C * ‖z‖ - A := by linarith only [hh]
    have hBase : 1 ≤ ‖z‖ := hR.trans hz.le
    have hFactor : 1 ≤ ‖z‖^(n-1) := one_le_pow₀ hBase
    exact hsmall.trans_le
      ((le_mul_of_one_le_right ((norm_nonneg (p.eval 0)).trans hsmall.le) hFactor).trans
        (manuscript_complex_polynomial_leading_term_lower_bound p hn z hBase))
  have hCont : Continuous (fun z : ℂ => p.eval z) := by
    simp only [Polynomial.eval_eq_sum, Polynomial.sum]
    exact continuous_finsetSum _ (fun k _ => continuous_const.mul (continuous_pow k))
  let B := Metric.closedBall (0 : ℂ) R
  have hB₀ : (0 : ℂ) ∈ B := by
    change dist 0 0 ≤ R
    rw [dist_self]
    exact zero_le_one.trans hR
  obtain ⟨z,hz,hMin⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMinOn
    ⟨0,hB₀⟩ hCont.norm.continuousOn
  refine ⟨z,fun w => ?_⟩
  by_cases hw : w ∈ B
  · exact hMin hw
  · have hw' : R < ‖w‖ := by
      apply lt_of_not_ge
      intro h
      apply hw
      change dist w 0 ≤ R
      rwa [dist_zero_right]
    exact (hMin hB₀).trans (hOutside w hw').le

end TuranConvex
