module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- Genuine finite independent product mass, including heterogeneous
finite symbol alphabets. -/
noncomputable def finiteProductMass {I:Type*} [Fintype I]
    {A:I → Type*} (μ:∀ i,A i → ℝ) (w:∀ i,A i) : ℝ :=
  ∏ i,μ i (w i)

theorem finiteProductMass_nonneg {I:Type*} [Fintype I]
    {A:I → Type*} (μ:∀ i,A i → ℝ) (hμ:∀ i x,0≤μ i x) (w:∀ i,A i) :
    0≤finiteProductMass μ w := by
  unfold finiteProductMass
  exact Finset.prod_nonneg (fun i _=>hμ i (w i))

theorem finiteProductMass_total {I:Type*} [Fintype I] [DecidableEq I]
    {A:I → Type*} [∀ i,Fintype (A i)] (μ:∀ i,A i → ℝ)
    (hμ:∀ i,∑ a:A i,μ i a=1) :
    ∑ w:∀ i,A i,finiteProductMass μ w=1 := by
  unfold finiteProductMass
  rw [←Fintype.prod_sum]
  simp only [hμ,Finset.prod_const_one]

/-- Probability mass of a fixed prescription on an exact finite
coordinate set, with all other coordinates unconstrained. -/
noncomputable def finiteCylinderMass {I:Type*} [Fintype I] [DecidableEq I]
    {A:I → Type*} [∀ i,Fintype (A i)] (μ:∀ i,A i → ℝ)
    (S:Finset I) (v:∀ i,A i) : ℝ := by
  classical
  exact ∑ w:∀ i,A i,if (∀ i∈S,w i=v i) then finiteProductMass μ w else 0

theorem finiteCylinderMass_eq {I:Type*} [Fintype I] [DecidableEq I]
    {A:I → Type*} [∀ i,Fintype (A i)] (μ:∀ i,A i → ℝ)
    (S:Finset I) (v:∀ i,A i) (hμ:∀ i,∑ a:A i,μ i a=1) :
    finiteCylinderMass μ S v=∏ i∈S,μ i (v i) := by
  classical
  let f : ∀ i,A i → ℝ := fun i a=>if i∈S then (if a=v i then μ i a else 0) else μ i a
  have hw (w:∀ i,A i) :
      (if (∀ i∈S,w i=v i) then finiteProductMass μ w else 0)=∏ i,f i (w i) := by
    by_cases h:∀ i∈S,w i=v i
    · rw [ite_eq_left h]
      unfold finiteProductMass
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi:i∈S
      · simp [f,hi,h i hi]
      · simp [f,hi]
    · rw [ite_eq_right h]
      obtain ⟨i,hi⟩:=not_forall.mp h
      have hiS:i∈S:=by
        by_contra hn
        exact hi (fun hm=>False.elim (hn hm))
      have hne:w i≠v i:=fun he=>hi (fun _=>he)
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f,hiS,hne])
  have hsum (i:I) : ∑ a:A i,f i a=if i∈S then μ i (v i) else 1 := by
    by_cases hi:i∈S
    · rw [ite_eq_left hi]
      simp only [f,hi,ite_true]
      rw [Finset.sum_eq_single (v i)]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hn
        exact False.elim (hn (Finset.mem_univ _))
    · simp only [f,hi,ite_false]
      exact hμ i
  unfold finiteCylinderMass
  calc
    _ = ∑ w:∀ i,A i,∏ i,f i (w i) := Finset.sum_congr rfl (fun w _=>hw w)
    _ = ∏ i,∑ a:A i,f i a := (Fintype.prod_sum f).symm
    _ = ∏ i,if i∈S then μ i (v i) else 1 := Finset.prod_congr rfl (fun i _=>hsum i)
    _ = _ := Finset.prod_ite_mem_eq S (fun i=>μ i (v i))

end Erdos1189
