module
public import TuranConvex.FiniteMonomialEvenize
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field

open Set Metric
open scoped BigOperators

namespace TuranConvex

@[expose] public noncomputable def actual_sphere_monomial_map (d : ℕ) (a : Fin d → ℕ) :
    C(sphere (0:EuclideanSpace ℝ (Fin d)) 1,ℝ) :=
  ⟨fun θ => ∏ i, (θ.val i)^(a i),
    continuous_finsetProd _ (fun i _ =>
      ((PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal).pow (a i))⟩

/-- An arbitrary actual even polynomial restriction belongs to a finite
even-monomial generator span. No coefficientwise parity is presumed. -/
public theorem actual_even_polynomial_bounded_span
    (d r : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (hDegree : P.totalDegree≤2*r)
    (he : ∀ z : Fin d → ℝ, MvPolynomial.eval (fun i => -z i) P = MvPolynomial.eval z P)
    (s : ℕ → Finset C(sphere (0:EuclideanSpace ℝ (Fin d)) 1,ℝ))
    (hs : ∀ m, ∀ a : Fin d → ℕ, (∑ i,a i)≤2*m →
      Even (∑ i,a i) → actual_sphere_monomial_map d a ∈ s m) :
    ∃ f ∈ Submodule.span ℝ (↑(s r) : Set C(sphere (0:EuclideanSpace ℝ (Fin d)) 1,ℝ)),
      ∀ θ : sphere (0:EuclideanSpace ℝ (Fin d)) 1, f θ = MvPolynomial.eval θ.val.ofLp P := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let S := sphere (0:E) 1
  let T := Submodule.span ℝ (↑(s r) : Set C(S,ℝ))
  let term (a : Fin d →₀ ℕ) : C(S,ℝ) :=
    if Even (∑ i,a i) then P.coeff a • actual_sphere_monomial_map d a else 0
  let f := ∑ a ∈ P.support, term a
  have hTerm (a : Fin d →₀ ℕ) (ha : a∈P.support) : term a ∈ T := by
    by_cases h : Even (∑ i,a i)
    · have hdeg : (∑ i,a i)≤2*r := by
        have hh := MvPolynomial.le_totalDegree ha
        have heq : (a.sum fun _ k=>k)=(∑ i,a i) := Finsupp.sum_fintype _ _ (fun _=>rfl)
        rw [heq] at hh
        exact hh.trans hDegree
      rw [show term a=P.coeff a • actual_sphere_monomial_map d a from ite_eq_left h]
      exact T.smul_mem _ (Submodule.subset_span (hs r a hdeg h))
    · rw [show term a=0 from ite_eq_right h]
      exact T.zero_mem
  have hf : f∈T := T.sum_mem (fun a ha => hTerm a ha)
  refine ⟨f,hf,?_⟩
  intro θ
  let z : Fin d → ℝ := θ.val.ofLp
  have hEval (w : Fin d → ℝ) :
      MvPolynomial.eval w P = ∑ a ∈ P.support, P.coeff a * (∏ i, (w i)^(a i)) := by
    have h := congrArg (MvPolynomial.eval w) P.as_sum
    rw [map_sum] at h
    refine h.trans ?_
    apply Finset.sum_congr rfl
    intro a _
    rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype]
    intro i
    exact pow_zero _
  have hAvg : MvPolynomial.eval z P =
      (MvPolynomial.eval z P+MvPolynomial.eval (fun i => -z i) P)/2 := by
    rw [he z]
    ring
  calc
    f θ = ∑ a ∈ P.support, (term a) θ := by
      exact map_sum (FunLike.evalAddMonoidHom C(S,ℝ) θ) term P.support
    _ = ∑ a ∈ P.support, P.coeff a *
      (((∏ i, (z i)^(a i))+(∏ i, (-z i)^(a i)))/2) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [finite_monomial_evenize]
      by_cases h : Even (∑ i,a i)
      · rw [show term a=P.coeff a • actual_sphere_monomial_map d a from ite_eq_left h, ite_eq_left h]
        rfl
      · rw [show term a=0 from ite_eq_right h, ite_eq_right h,mul_zero]
        rfl
    _ = (MvPolynomial.eval z P+MvPolynomial.eval (fun i => -z i) P)/2 := by
      rw [hEval z,hEval (fun i => -z i),← Finset.sum_add_distrib,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := hAvg.symm

end TuranConvex
