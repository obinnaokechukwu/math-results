module
public import TuranConvex.ActualCasimirPolynomialEval
public import TuranConvex.ActualPolynomialCasimirLowerRemainderSpan
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Set Metric
open scoped BigOperators

namespace TuranConvex

/-- Actual Casimir preserves the exact even polynomial filtration and
acts modulo its preceding span by the actual degree-2m eigenvalue.
The zero-degree case is included without any unproved harmonic theory. -/
public theorem actual_casimir_polynomial_filtration
    (d m : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (hDegree : P.totalDegree≤2*m)
    (hParity : ∀ a∈P.support, Even (∑ i:Fin d,a i))
    (s : ℕ→Finset C(sphere (0:EuclideanSpace ℝ (Fin d)) 1,ℝ))
    (hcover : ∀ n,∀ a:Fin d→ℕ,(∑ i,a i)≤2*n→Even (∑ i,a i)→
      actual_sphere_monomial_map d a∈s n) :
    let E := EuclideanSpace ℝ (Fin d)
    let S := sphere (0:E) 1
    let eig := (2*(m:ℝ))*(2*(m:ℝ)+(d:ℝ)-2)
    ∃ R : C(S,ℝ), (if m=0 then R=0 else
        R∈Submodule.span ℝ (↑(s (m-1)):Set C(S,ℝ))) ∧
      ∀ θ:S, MvPolynomial.eval θ.val.ofLp (actual_casimir_polynomial d P)=
        eig*MvPolynomial.eval θ.val.ofLp P+R θ := by
  classical
  intro E S eig
  let M := actual_sphere_monomial_map d
  let Deg := fun a:Fin d→₀ ℕ=>∑ i:Fin d,a i
  let e := fun l:ℕ=>(l:ℝ)*((l:ℝ)+(d:ℝ)-2)
  let down := fun (a:Fin d→₀ ℕ) (i:Fin d)=>Function.update (fun k=>a k) i (a i-2)
  have hP (θ:S) : MvPolynomial.eval θ.val.ofLp P=∑ a∈P.support,P.coeff a*M (fun k=>a k) θ := by
    conv_lhs => rw [P.as_sum,map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype]
    · rfl
    · intro k
      exact pow_zero _
  have hCas (θ:S) :
      MvPolynomial.eval θ.val.ofLp (actual_casimir_polynomial d P)=
        ∑ a∈P.support,P.coeff a*(e (Deg a)*M (fun k=>a k) θ-
          ∑ i:Fin d,(a i:ℝ)*((a i:ℝ)-1)*M (down a i) θ) := by
    have hh := actual_casimir_polynomial_eval d P θ.val (mem_sphere_zero_iff_norm.mp θ.property)
    have hMap (a:Fin d→ℕ) : M a θ=∏ i:Fin d,(θ.val i)^(a i) := rfl
    simpa only [hMap,Nat.cast_sum,e,Deg,down] using hh
  by_cases hm:m=0
  · subst m
    refine ⟨0,by simp,?_⟩
    intro θ
    rw [hCas]
    have hDeg0 (a:Fin d→₀ ℕ) (ha:a∈P.support) : Deg a=0 := by
      have ht := MvPolynomial.le_totalDegree ha
      have heq : (a.sum fun _ k=>k)=Deg a := Finsupp.sum_fintype _ _ (fun _=>rfl)
      rw [heq] at ht
      exact Nat.eq_zero_of_le_zero (ht.trans (by simpa using hDegree))
    have ha0 (a:Fin d→₀ ℕ) (ha:a∈P.support) (i:Fin d) : a i=0 := by
      have hi := Finset.sum_erase_add Finset.univ (fun k:Fin d=>a k) (Finset.mem_univ i)
      change (∑ k∈Finset.univ.erase i,a k)+a i=Deg a at hi
      rw [hDeg0 a ha] at hi
      omega
    have hs : (∑ a∈P.support,P.coeff a*(e (Deg a)*M (fun k=>a k) θ-
          ∑ i:Fin d,(a i:ℝ)*((a i:ℝ)-1)*M (down a i) θ))=0 := by
      apply Finset.sum_eq_zero
      intro a ha
      simp [hDeg0 a ha,ha0 a ha,e]
    rw [hs]
    simp [eig]
  · obtain ⟨R,hR,hRval⟩ := actual_polynomial_casimir_lower_remainder_span d m
      (Nat.pos_of_ne_zero hm) P hDegree hParity s hcover
    refine ⟨R,by simpa only [ite_eq_right hm] using hR,?_⟩
    intro θ
    rw [hCas,hP,hRval]
    have hEig : eig=e (2*m) := by simp [eig,e,Nat.cast_mul]
    rw [hEig]
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring

end TuranConvex
