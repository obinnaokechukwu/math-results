module
public import Erdos1189.DensityTableCrossing
public import Erdos1189.DensitySupplyReadback
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset
open scoped BigOperators

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
  {b h:ℕ} {large:Fin b↪I} {u:I→ℕ} {x:ℕ}

/-- The actual mandatory number is the sum of each tuple's mandatory
multiplier count. Distinct original tuple supports and base factors
recover both labels, by the same physical integer map. -/
theorem density_mandatory_card_readback (Y H:ℕ) (p:ConstructionCoordinate I Q h b→ℕ)
    (hp:Function.Injective p) (hPrime:∀ i,(p i).Prime) (hY:∀ i,Y<p i) :
    (supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p).card=
      ∑ j:DensityTuple Q large u x,(mandatoryPatternMultipliers Y H j.1).card := by
  rw [supplyMandatoryModuli_card_exact Y H p hp hPrime hY,constructionPatternCard,
    ←density_tuple_sum (Q:=Q) (actualMandatoryCount Y H)]
  rfl

omit [∀ a,DecidableEq (Q a)] in
/-- Exact row count after choosing a synchronized prefix: mandatory
pattern rows, optional pattern rows and the real five control blocks.
No independent row-order surrogate enters the equation. -/
theorem density_table_size_split (Y H:ℕ)
    (P:Finset (DensityIncrement (fun A:ConstructionType large u x=>(optionalPatternMultipliers Y H A).card)))
    (root:ℕ) (s:I→Fin h→ℕ) (t:Fin b→ℕ) (l:I→ℕ) (D:ℕ) (c:∀ a,Q a→Fin h→ℕ) :
    Fintype.card (ConstructionRow (densityTableWeights Y H P) root s t l D c
      (constructionWstar (densityTableWeights Y H P)))=
      (∑ j:DensityTuple Q large u x,(mandatoryPatternMultipliers Y H j.1).card)+
      (∑ j:DensityTuple Q large u x,synchronizedCount
        (fun A:ConstructionType large u x=>(optionalPatternMultipliers Y H A).card) P j.1)+
      Fintype.card (ConstructionControl large root s t l D c (constructionWstar (densityTableWeights Y H P))) := by
  change Fintype.card (ConstructionPattern Q (densityTableWeights Y H P) ⊕
    ConstructionControl large root s t l D c (constructionWstar (densityTableWeights Y H P)))=_
  rw [Fintype.card_sum,constructionPatternCard]
  rw [←density_tuple_sum (Q:=Q) (densityTableWeights Y H P)]
  unfold densityTableWeights
  rw [sum_add_distrib]

end Erdos1189
