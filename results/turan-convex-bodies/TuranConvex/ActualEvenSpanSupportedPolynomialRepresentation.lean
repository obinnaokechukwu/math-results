module
public import TuranConvex.ActualEvenPolynomialBoundedSpan
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Ring

open Set Metric
open scoped BigOperators
namespace TuranConvex

/-- Every element of the finite even monomial restriction span V_m
has an actual ambient polynomial representative whose every supported
monomial has even total degree, and total degree is at most 2m.
This preserves the exact two-degree gap in the rotation Casimir. -/
public theorem actual_even_span_supported_polynomial_representation
    (d m : ℕ)
    (s : ℕ→Finset C(sphere (0:EuclideanSpace ℝ (Fin d)) 1,ℝ))
    (hmem : ∀ n,∀ v∈s n,∃ a:Fin d→ℕ,
      (∑ i,a i)≤2*n ∧ Even (∑ i,a i) ∧ v=actual_sphere_monomial_map d a)
    (x : C(sphere (0:EuclideanSpace ℝ (Fin d)) 1,ℝ))
    (hx : x∈Submodule.span ℝ (↑(s m):Set C(sphere (0:EuclideanSpace ℝ (Fin d)) 1,ℝ))) :
    ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree≤2*m ∧
      (∀ b∈P.support, Even (∑ i,b i)) ∧
      (∀ θ : sphere (0:EuclideanSpace ℝ (Fin d)) 1,
        x θ=MvPolynomial.eval θ.val.ofLp P) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let S := sphere (0:E) 1
  let prop (v:C(S,ℝ)) := ∃ P:MvPolynomial (Fin d) ℝ, P.totalDegree≤2*m ∧
    (∀ b∈P.support,Even (∑ i,b i)) ∧
    (∀ θ:S,v θ=MvPolynomial.eval θ.val.ofLp P)
  change prop x
  refine Submodule.span_induction (p := fun v _=>prop v) ?_ ?_ ?_ ?_ hx
  · intro v hv
    obtain ⟨a,ha,he,rfl⟩ := hmem m v hv
    let α : Fin d→₀ ℕ := Finsupp.equivFunOnFinite.symm a
    let P : MvPolynomial (Fin d) ℝ := MvPolynomial.monomial α 1
    have hα (i:Fin d) : α i=a i := rfl
    have hEval (z:Fin d→ℝ) : MvPolynomial.eval z P=∏ i:Fin d,z i^(a i) := by
      dsimp only [P]
      rw [MvPolynomial.eval_monomial,one_mul,Finsupp.prod_fintype]
      · apply Finset.prod_congr rfl
        intro i _
        rw [hα]
      · intro i
        exact pow_zero _
    have hP : P.totalDegree≤2*m := by
      dsimp only [P]
      rw [MvPolynomial.totalDegree_monomial α (one_ne_zero : (1:ℝ)≠0),Finsupp.sum_fintype]
      · simpa only [hα] using ha
      · intro i
        rfl
    refine ⟨P,hP,?_,?_⟩
    · intro β hβ
      have h : β=α := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hβ)
      rw [h]
      simpa only [hα] using he
    · intro θ
      rw [hEval]
      rfl
  · refine ⟨0,by simp,fun _=>by simp,fun _=>by simp⟩
  · intro v w _ _ hv hw
    obtain ⟨P,hP,hPe,hPv⟩ := hv
    obtain ⟨Q,hQ,hQe,hQw⟩ := hw
    refine ⟨P+Q,(MvPolynomial.totalDegree_add P Q).trans (max_le hP hQ),?_,?_⟩
    · intro β hβ
      rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with h|h
      · exact hPe β h
      · exact hQe β h
    · intro θ
      change v θ+w θ=_
      rw [map_add,hPv,hQw]
  · intro a v _ hv
    obtain ⟨P,hP,hPe,hPv⟩ := hv
    refine ⟨MvPolynomial.C a*P,?_,?_,?_⟩
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa only [MvPolynomial.totalDegree_C,zero_add] using hP)
    · intro β hβ
      rw [← MvPolynomial.smul_eq_C_mul] at hβ
      exact hPe β (MvPolynomial.support_smul hβ)
    · intro θ
      change a*v θ=_
      rw [map_mul,MvPolynomial.eval_C,hPv]

end TuranConvex
