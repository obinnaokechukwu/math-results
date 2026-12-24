module
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Analysis.Complex.Basic
import TuranConvex.ManuscriptBoasKacFTALocalComplexDescent
import TuranConvex.ManuscriptBoasKacFTAGlobalPolynomialMinimum
import Mathlib.Tactic.Ring

open Polynomial

namespace TuranConvex

public theorem manuscript_actual_elementary_complex_polynomial_has_root
    (p : ℂ[X]) (hn : 0 < p.natDegree) :
    ∃ z : ℂ, IsRoot p z := by
  obtain ⟨z,hMin⟩ := manuscript_complex_polynomial_norm_attains_global_minimum p hn
  refine ⟨z,?_⟩
  change p.eval z = 0
  by_contra hA
  let A := p.eval z
  let q := p.comp (X + C z) - C A
  have hq₀ : q ≠ 0 := by
    intro h
    have hEq : p.comp (X + C z) = C A := sub_eq_zero.mp h
    have hh : (p.comp (X + C z)).natDegree = (C A).natDegree :=
      congrArg Polynomial.natDegree hEq
    rw [natDegree_comp, natDegree_X_add_C, mul_one, natDegree_C] at hh
    exact (Nat.ne_of_gt hn) hh
  have hqEval (w : ℂ) : q.eval w = p.eval (z+w) - A := by
    change (p.comp (X+C z) - C A).eval w = _
    rw [eval_sub, eval_comp, eval_add, eval_X, eval_C, eval_C, add_comm w z]
  have hz : IsRoot q 0 := by
    change q.eval 0 = 0
    rw [hqEval,add_zero]
    change A-A = 0
    exact sub_self _
  let m := q.rootMultiplicity 0
  have hm : 0 < m := (rootMultiplicity_pos hq₀).mpr hz
  obtain ⟨T,hQT,hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq₀ (0 : ℂ)
  rw [map_zero,sub_zero] at hQT hnd
  have hT₀ : T.eval 0 ≠ 0 := by
    intro h
    exact hnd (by simpa only [map_zero, sub_zero] using (dvd_iff_isRoot (p := T) (a := 0)).mpr h)
  have hT : Continuous (fun w : ℂ => T.eval w) := by
    simp only [Polynomial.eval_eq_sum, Polynomial.sum]
    exact continuous_finsetSum _ (fun k _ => continuous_const.mul (continuous_pow k))
  obtain ⟨w,hw⟩ := manuscript_complex_first_nonzero_local_factor_strict_descent
    A hA m hm (fun w => T.eval w) hT.continuousAt hT₀
  have hFactor := congrArg (fun p : ℂ[X] => p.eval w) hQT
  change q.eval w = (X^m*T).eval w at hFactor
  rw [hqEval,eval_mul,eval_pow,eval_X] at hFactor
  have he : p.eval (z+w) = A + w^m * T.eval w := by rw [← hFactor]; ring
  exact (not_lt_of_ge (hMin (z+w))) (he.symm ▸ hw)

end TuranConvex
