module
public import Erdos1189.FiniteProductMass

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Independent bin events factor exactly, even when the event in a
bin means matching a prescribed symbol rather than a prescribed full
bin sample. This is the product of 1/n_a factors in (hit). -/
theorem finite_rectangular_event_mass {I:Type*} [Fintype I] [DecidableEq I]
    {A:I → Type*} [∀ i,Fintype (A i)] (μ:∀ i,A i → ℝ)
    (S:Finset I) (P:∀ i,A i → Prop) (hμ:∀ i,∑ a:A i,μ i a=1) :
    (∑ w:∀ i,A i,if (∀ i∈S,P i (w i)) then finiteProductMass μ w else 0)=
      ∏ i∈S,∑ a:A i,if P i a then μ i a else 0 := by
  let f:∀ i,A i → ℝ:=fun i a=>if i∈S then (if P i a then μ i a else 0) else μ i a
  have hprod (w:∀ i,A i):
      (if (∀ i∈S,P i (w i)) then finiteProductMass μ w else 0)=∏ i,f i (w i) := by
    by_cases h:∀ i∈S,P i (w i)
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
        exact hi (fun hh=>False.elim (hn hh))
      have hn:¬P i (w i):=fun he=>hi (fun _=>he)
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f,hiS,hn])
  have hs (i:I):∑ a:A i,f i a =
      if i∈S then ∑ a:A i,if P i a then μ i a else 0 else 1 := by
    by_cases hi:i∈S
    · simp [f,hi]
    · simp [f,hi,hμ i]
  calc
    _ = ∑ w:∀ i,A i,∏ i,f i (w i) := Finset.sum_congr rfl (fun w _=>hprod w)
    _ = ∏ i,∑ a:A i,f i a := (Fintype.prod_sum f).symm
    _ = ∏ i,if i∈S then ∑ a:A i,if P i a then μ i a else 0 else 1 :=
      Finset.prod_congr rfl (fun i _=>hs i)
    _ = _ := Finset.prod_ite_mem_eq S _

end Erdos1189
