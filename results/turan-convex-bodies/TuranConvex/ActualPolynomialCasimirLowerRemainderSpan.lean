module
public import TuranConvex.ActualEvenPolynomialBoundedSpan
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Ring

open Set Metric
open scoped BigOperators
namespace TuranConvex

/-- Literal lower-degree remainder of the sphere Casimir on any
coefficientwise even polynomial of degree ≤2m. The degree-2m scalar
eigenvalue cancels exactly, and each physical monomial left lies in
V_(m−1), including zero and one exponents. -/
public theorem actual_polynomial_casimir_lower_remainder_span
    (d m : ℕ) (hm : 0<m) (P : MvPolynomial (Fin d) ℝ)
    (hDegree : P.totalDegree≤2*m)
    (hParity : ∀ a∈P.support, Even (∑ i:Fin d,a i))
    (s : ℕ→Finset C(sphere (0:EuclideanSpace ℝ (Fin d)) 1,ℝ))
    (hcover : ∀ n,∀ a:Fin d→ℕ,(∑ i,a i)≤2*n→Even (∑ i,a i)→
      actual_sphere_monomial_map d a∈s n) :
    let E := EuclideanSpace ℝ (Fin d)
    let S := sphere (0:E) 1
    let M := actual_sphere_monomial_map d
    let Deg := fun a:Fin d→₀ ℕ=>∑ i:Fin d,a i
    let eig := fun l:ℕ=>(l:ℝ)*((l:ℝ)+(d:ℝ)-2)
    let down := fun (a:Fin d→₀ ℕ) (i:Fin d)=>Function.update (fun k=>a k) i (a i-2)
    ∃ R ∈ Submodule.span ℝ (↑(s (m-1)):Set C(S,ℝ)),
      ∀ θ:S, R θ =
        ∑ a∈P.support, P.coeff a*((eig (Deg a)-eig (2*m))*M a θ-
          ∑ i:Fin d,(a i:ℝ)*((a i:ℝ)-1)*M (down a i) θ) := by
  classical
  intro E S M Deg eig down
  let V := Submodule.span ℝ (↑(s (m-1)):Set C(S,ℝ))
  let term := fun (a:Fin d→₀ ℕ)=>
    (eig (Deg a)-eig (2*m)) • M a-
      ∑ i:Fin d, ((a i:ℝ)*((a i:ℝ)-1)) • M (down a i)
  let R := ∑ a∈P.support, P.coeff a • term a
  have hDeg (a:Fin d→₀ ℕ) (ha:a∈P.support) : Deg a≤2*m := by
    have h := MvPolynomial.le_totalDegree ha
    have heq : (a.sum fun _ k=>k)=Deg a := Finsupp.sum_fintype _ _ (fun _=>rfl)
    rw [heq] at h
    exact h.trans hDegree
  have hTop (a:Fin d→₀ ℕ) (ha:a∈P.support) :
      (eig (Deg a)-eig (2*m)) • M a∈V := by
    by_cases heq : Deg a=2*m
    · rw [heq,sub_self,zero_smul]
      exact V.zero_mem
    · have hle := hDeg a ha
      have hpar : Even (Deg a) := hParity a ha
      have hlt : Deg a≤2*(m-1) := by
        obtain ⟨k,hk⟩ := hpar
        omega
      exact V.smul_mem _ (Submodule.subset_span (hcover (m-1) a hlt hpar))
  have hLower (a:Fin d→₀ ℕ) (ha:a∈P.support) (i:Fin d) :
      ((a i:ℝ)*((a i:ℝ)-1)) • M (down a i)∈V := by
    by_cases hi:a i<2
    · have h : a i=0 ∨ a i=1 := by omega
      rcases h with h|h
      · rw [h,Nat.cast_zero,zero_mul,zero_smul]
        exact V.zero_mem
      · rw [h,Nat.cast_one,sub_self,mul_zero,zero_smul]
        exact V.zero_mem
    · have htwo : 2≤a i := Nat.le_of_not_gt hi
      let b := down a i
      have hErase : (∑ k∈Finset.univ.erase i,b k)=∑ k∈Finset.univ.erase i,a k := by
        apply Finset.sum_congr rfl
        intro k hk
        exact Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
      have hb := Finset.sum_erase_add Finset.univ b (Finset.mem_univ i)
      have ha' := Finset.sum_erase_add Finset.univ (fun k:Fin d=>a k) (Finset.mem_univ i)
      have hsum : (∑ k:Fin d,b k)+2=Deg a := by
        rw [←hb,hErase,show b i=a i-2 from Function.update_self _ _ _,add_assoc,Nat.sub_add_cancel htwo]
        exact ha'
      have hle := hDeg a ha
      have hbdeg : (∑ k:Fin d,b k)≤2*(m-1) := by omega
      have hpar : Even (∑ k:Fin d,b k) := by
        obtain ⟨t,ht⟩ := hParity a ha
        change Deg a=t+t at ht
        exact ⟨t-1,by omega⟩
      exact V.smul_mem _ (Submodule.subset_span (hcover (m-1) b hbdeg hpar))
  have hTerm (a:Fin d→₀ ℕ) (ha:a∈P.support) : term a∈V :=
    V.sub_mem (hTop a ha) (V.sum_mem (fun i _=>hLower a ha i))
  have hR : R∈V := V.sum_mem (fun a ha=>V.smul_mem _ (hTerm a ha))
  refine ⟨R,hR,?_⟩
  intro θ
  change (∑ a∈P.support,P.coeff a • term a) θ=_
  rw [show (∑ a∈P.support,P.coeff a • term a) θ=
      ∑ a∈P.support,(P.coeff a • term a) θ from
    map_sum (FunLike.evalAddMonoidHom C(S,ℝ) θ) _ _]
  apply Finset.sum_congr rfl
  intro a _
  change P.coeff a*((eig (Deg a)-eig (2*m))*M a θ-
    (∑ i:Fin d,((a i:ℝ)*((a i:ℝ)-1)) • M (down a i)) θ)=_
  rw [show (∑ i:Fin d,((a i:ℝ)*((a i:ℝ)-1)) • M (down a i)) θ =
    ∑ i:Fin d,(((a i:ℝ)*((a i:ℝ)-1)) • M (down a i)) θ from
      map_sum (FunLike.evalAddMonoidHom C(S,ℝ) θ) _ _]
  rfl

end TuranConvex
