module
public import Erdos1189.GlobalSmallPatternProbability
public import Erdos1189.LastDigitProbability

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Exact probability of matching a candidate's prescribed small tuple
and its last-prime symbol. Earlier large symbol requirements have
been dropped, as in (hit); no conditioning on the good event occurs. -/
theorem last_small_tuple_mass {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ i,Fintype (Q i)] [∀ i,DecidableEq (Q i)]
    {Code:I → Type*} [∀ i,DecidableEq (Code i)]
    (T:∀ i:I,Finset (Code i)) (p:∀ i,Q i → ℕ) (small:Finset I)
    (t:∀ i,Q i → Option (↥(T i))) (R:∀ i q,Finset (Fin (p i q)))
    (S:∀ i q,Code i → Finset (Fin (p i q)))
    (hT:∀ i,(T i).Nonempty) (hp:∀ i q,0<p i q)
    (hA:∀ i∈small,∀ q z,
      (reservedAlphabet (t i q) (R i q) (fun y:↥(T i)=>S i q y.val) z).Nonempty)
    (B:Finset I) (hB:B⊆small) (tuple:∀ i:↥B,Q i.val)
    (v:∀ q:Σ i:I,Q i,Fin (p q.1 q.2))
    {D:Type*} [Fintype D] [DecidableEq D] (A:Finset D) (last:D) :
    let E:=B.attach.image (fun i=>(⟨i.val,tuple i⟩:Σ a:I,Q a))
    (∑ z:((∀ i,↥(T i)) × (∀ q:Σ i:I,Q i,Fin (p q.1 q.2)))×D,
      if (∀ q∈E,z.1.2 q=v q) ∧ z.2=last then
        (globalCodeMass T z.1.1*finiteProductMass (globalSymbolMass T p small t R S z.1.1) z.1.2)*
          uniformDigitMass A z.2 else 0)=
      (∏ i∈B.attach,reservationMarginal (t i.val (tuple i)) (R i.val (tuple i))
        (fun z:↥(T i.val)=>S i.val (tuple i) z.val)
        (v ⟨i.val,tuple i⟩))*uniformDigitMass A last := by
  let E:=B.attach.image (fun i=>(⟨i.val,tuple i⟩:Σ a:I,Q a))
  let Z:Type _:= (∀ i,↥(T i)) × (∀ q:Σ i:I,Q i,Fin (p q.1 q.2))
  let m:Z → ℝ:=fun z=>globalCodeMass T z.1*finiteProductMass (globalSymbolMass T p small t R S z.1) z.2
  let P:Z → Prop:=fun z=>∀ q∈E,z.2 q=v q
  change (∑ z:Z×D,if (∀ q∈E,z.1.2 q=v q) ∧ z.2=last then
    m z.1*uniformDigitMass A z.2 else 0)=_
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ z:Z,(if P z then m z else 0)*uniformDigitMass A last := by
      apply Finset.sum_congr rfl
      intro z _
      have hrow: (∀ q∈E,z.2 q=v q)↔P z:=Iff.rfl
      by_cases hz:P z
      · rw [ite_eq_left hz,Finset.sum_eq_single last]
        · rw [ite_eq_left ⟨hrow.mpr hz,rfl⟩]
        · intro k _ hk
          rw [ite_eq_right (fun h=>hk h.2)]
        · intro hn
          exact False.elim (hn (Finset.mem_univ _))
      · rw [ite_eq_right hz,zero_mul]
        apply Finset.sum_eq_zero
        intro k _
        exact ite_eq_right (fun h=>hz (hrow.mp h.1))
    _ = (∑ z:Z,if P z then m z else 0)*uniformDigitMass A last := (Finset.sum_mul _ _ _).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      exact congrArg (fun x:ℝ=>x*uniformDigitMass A last)
        (global_small_tuple_probability T p small t R S hT hp hA B hB tuple v)

end Erdos1189
