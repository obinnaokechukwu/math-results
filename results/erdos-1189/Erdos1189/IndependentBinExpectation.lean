module
public import Erdos1189.FiniteProductMass

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- When each factor depends on a distinct bin's selected codeword,
conditional expectation under the independent code law factorizes
exactly. This also applies when the factors themselves are conditional
prime-symbol probabilities. -/
theorem finite_product_expectation {I:Type*} [Fintype I] [DecidableEq I]
    {A:I → Type*} [∀ i,Fintype (A i)] (μ:∀ i,A i → ℝ)
    (S:Finset I) (f:∀ i,A i → ℝ) (hμ:∀ i,∑ x:A i,μ i x=1) :
    (∑ z:∀ i,A i,finiteProductMass μ z*(∏ i∈S,f i (z i)))=
      ∏ i∈S,∑ x:A i,μ i x*f i x := by
  let g:∀ i,A i → ℝ:=fun i x=>μ i x*(if i∈S then f i x else 1)
  have hg (i:I):∑ x:A i,g i x=
      if i∈S then ∑ x:A i,μ i x*f i x else 1 := by
    by_cases hi:i∈S
    · simp [g,hi]
    · simp [g,hi,hμ i]
  calc
    _ = ∑ z:∀ i,A i,∏ i,g i (z i) := by
      apply Finset.sum_congr rfl
      intro z _
      unfold finiteProductMass
      rw [←Finset.prod_ite_mem_eq S (fun i=>f i (z i)),←Finset.prod_mul_distrib]
    _ = ∏ i,∑ x:A i,g i x := (Fintype.prod_sum g).symm
    _ = ∏ i,if i∈S then ∑ x:A i,μ i x*f i x else 1 :=
      Finset.prod_congr rfl (fun i _=>hg i)
    _ = _ := Finset.prod_ite_mem_eq S _

end Erdos1189
