module
public import Erdos1189.GlobalSmallSampleLaw
public import Erdos1189.IndependentBinExpectation
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Original small-tuple hit probability: one actual prime per bin.
Conditional cylinder expansion followed by independent averaging over
the genuine selected codeword rosters gives exactly the product of
the reservation marginals, on the original (unconditioned) sample. -/
theorem global_small_tuple_probability {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ i,Fintype (Q i)] [∀ i,DecidableEq (Q i)]
    {Code:I → Type*} [∀ i,DecidableEq (Code i)]
    (T:∀ i:I,Finset (Code i)) (p:∀ i,Q i → ℕ) (small:Finset I)
    (t:∀ i,Q i → Option (↥(T i))) (R:∀ i q,Finset (Fin (p i q)))
    (S:∀ i q,Code i → Finset (Fin (p i q)))
    (hT:∀ i,(T i).Nonempty) (hp:∀ i q,0<p i q)
    (hA:∀ i∈small,∀ q z,
      (reservedAlphabet (t i q) (R i q) (fun y:↥(T i)=>S i q y.val) z).Nonempty)
    (B:Finset I) (hB:B⊆small) (tuple:∀ i:↥B,Q i.val)
    (v:∀ q:Σ i:I,Q i,Fin (p q.1 q.2)) :
    let E:=B.attach.image (fun i=>(⟨i.val,tuple i⟩:Σ a:I,Q a))
    (∑ z:∀ i,↥(T i),∑ x:∀ q:Σ i:I,Q i,Fin (p q.1 q.2),
      if (∀ q∈E,x q=v q) then
        globalCodeMass T z*finiteProductMass (globalSymbolMass T p small t R S z) x
      else 0)=
      ∏ i∈B.attach,reservationMarginal (t i.val (tuple i)) (R i.val (tuple i))
        (fun z:↥(T i.val)=>S i.val (tuple i) z.val)
        (v ⟨i.val,tuple i⟩) := by
  let E:=B.attach.image (fun i=>(⟨i.val,tuple i⟩:Σ a:I,Q a))
  let pcode:∀ i,↥(T i) → ℝ:=fun i _=>1/((T i).card:ℝ)
  let f:∀ i,↥(T i) → ℝ:=fun i z=>if hi:i∈B then
    uniformDigitMass (reservedAlphabet (t i (tuple ⟨i,hi⟩)) (R i (tuple ⟨i,hi⟩))
      (fun y:↥(T i)=>S i (tuple ⟨i,hi⟩) y.val) z) (v ⟨i,tuple ⟨i,hi⟩⟩)
    else 1
  have hrow (z:∀ i,↥(T i)):
      (∏ q∈E,globalSymbolMass T p small t R S z q (v q))=
        ∏ i∈B,f i (z i) := by
    unfold E
    rw [Finset.prod_image]
    · rw [←Finset.prod_attach B (fun i=>f i (z i))]
      apply Finset.prod_congr rfl
      intro i _
      simp [globalSymbolMass,hB i.property,f,i.property]
    · intro i _ j _ he
      exact Subtype.ext (congrArg Sigma.fst he)
  have hcode:∀ i,∑ z:↥(T i),pcode i z=1 := by
    intro i
    simp only [pcode,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    exact mul_one_div_cancel (by exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.mpr (hT i))))
  have hs (z:∀ i,↥(T i)):
      (∑ x:∀ q:Σ i:I,Q i,Fin (p q.1 q.2),
      if (∀ q∈E,x q=v q) then
        globalCodeMass T z*finiteProductMass (globalSymbolMass T p small t R S z) x
      else 0)= globalCodeMass T z*(∏ i∈B,f i (z i)) := by
    calc
      _ = globalCodeMass T z*finiteCylinderMass (globalSymbolMass T p small t R S z) E v := by
        unfold finiteCylinderMass
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx:∀ q∈E,x q=v q <;> simp [hx]
      _ = _ := by rw [finiteCylinderMass_eq _ E v
          (globalSymbolMass_total T p small t R S hp hA z),hrow]
  calc
    _ = ∑ z:∀ i,↥(T i),globalCodeMass T z*(∏ i∈B,f i (z i)) :=
      Finset.sum_congr rfl (fun z _=>hs z)
    _ = ∏ i∈B,∑ z:↥(T i),pcode i z*f i z :=
      finite_product_expectation pcode B f hcode
    _ = _ := by
      rw [←Finset.prod_attach B (fun i=>∑ z:↥(T i),pcode i z*f i z)]
      apply Finset.prod_congr rfl
      intro i _
      simp only [f,i.property,dite_eq_left,pcode]
      unfold reservationMarginal
      rw [←Finset.mul_sum,Fintype.card_coe]
      ring

end Erdos1189
