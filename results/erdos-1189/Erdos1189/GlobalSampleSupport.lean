module
public import Erdos1189.GlobalSmallSampleLaw

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- A positive actual conditional sample matching a reserved small
symbol must have the genuinely restricting codeword of that prime.
This is the exact prior-slot uniqueness input used by the pointwise
test argument. -/
theorem globalSmall_reserved_match {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ i,Fintype (Q i)] {Code:I → Type*} [∀ i,DecidableEq (Code i)]
    (T:∀ i:I,Finset (Code i)) (p:∀ i,Q i → ℕ) (small:Finset I)
    (t:∀ i,Q i → Option (↥(T i))) (R:∀ i q,Finset (Fin (p i q)))
    (S:∀ i q,Code i → Finset (Fin (p i q)))
    (z:∀ i,↥(T i)) (v:∀ q:Σ i:I,Q i,Fin (p q.1 q.2))
    (hpos:0<finiteProductMass (globalSymbolMass T p small t R S z) v)
    (q:Σ i:I,Q i) (hq:q.1∈small) (hv:v q∈R q.1 q.2) :
    t q.1 q.2=some (z q.1) := by
  by_contra h
  have hz:globalSymbolMass T p small t R S z q (v q)=0 := by
    rw [globalSymbolMass,ite_eq_left hq,reservedAlphabet,ite_eq_right h]
    unfold uniformDigitMass
    rw [ite_eq_right (fun hm=>(Finset.mem_sdiff.mp hm).2 hv)]
  unfold finiteProductMass at hpos
  rw [Finset.prod_eq_zero (Finset.mem_univ q) hz] at hpos
  exact (lt_irrefl _ hpos)

end Erdos1189
