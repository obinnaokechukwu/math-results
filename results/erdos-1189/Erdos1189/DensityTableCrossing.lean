module
public import Erdos1189.DensityReceiptPhysical
public import Erdos1189.ConstructionSizeChange
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open Finset
open scoped BigOperators

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)] {b h:ℕ}
  {large:Fin b↪I} {u:I→ℕ} {x:ℕ}

noncomputable def densityTableWeights (Y H:ℕ)
    (P:Finset (DensityIncrement (fun A:ConstructionType large u x=>(optionalPatternMultipliers Y H A).card)))
    (A:ConstructionType large u x) : ℕ :=
  (mandatoryPatternMultipliers Y H A).card+
    synchronizedCount (fun A:ConstructionType large u x=>(optionalPatternMultipliers Y H A).card) P A

omit [Fintype I] in
theorem densityTableWeights_bounds (Y H:ℕ)
    (P:Finset (DensityIncrement (fun A:ConstructionType large u x=>(optionalPatternMultipliers Y H A).card)))
    (A:ConstructionType large u x) :
    (mandatoryPatternMultipliers Y H A).card≤densityTableWeights Y H P A ∧
      densityTableWeights Y H P A≤(actualPatternMultipliers Y H A).card := by
  have hM:mandatoryPatternMultipliers Y H A⊆actualPatternMultipliers Y H A:=filter_subset _ _
  have hC:=synchronizedCount_le (fun A:ConstructionType large u x=>(optionalPatternMultipliers Y H A).card) P A
  have hCapEq:(optionalPatternMultipliers Y H A).card =
      (actualPatternMultipliers Y H A).card-(mandatoryPatternMultipliers Y H A).card:=by
    unfold optionalPatternMultipliers
    exact card_sdiff_of_subset hM
  rw [hCapEq] at hC
  have hMcard:=card_le_card hM
  unfold densityTableWeights
  omega

omit [Fintype I] in
theorem densityTableWeights_insert (Y H:ℕ)
    (P:Finset (DensityIncrement (fun A:ConstructionType large u x=>(optionalPatternMultipliers Y H A).card)))
    (e:DensityIncrement (fun A:ConstructionType large u x=>(optionalPatternMultipliers Y H A).card)) (he:e∉P) :
    densityTableWeights Y H (insert e P)=increaseType (densityTableWeights Y H P) e.1 := by
  funext A
  rw [increaseType_value]
  unfold densityTableWeights
  rw [synchronizedCount_insert _ P e he]
  omega

omit [∀ a,DecidableEq (Q a)] in
/-- Actual full table counts drive the fractional crossing. The
bounded step is the verified signed construction increment, not a
monotonicity hypothesis. The base auxiliary cost is fixed before the
optional exact adjustment. -/
theorem density_table_crossing (Y H base k bound:ℕ)
    (root:ℕ) (s:I→Fin h→ℕ) (t:Fin b→ℕ) (l:I→ℕ) (D:ℕ) (c:∀ a,Q a→Fin h→ℕ)
    (hCap:∀ (w:ConstructionType large u x→ℕ),
      (∀ A,(mandatoryPatternMultipliers Y H A).card≤w A ∧ w A≤(actualPatternMultipliers Y H A).card)→
      ∀ j,constructionWstar w j+1≤D)
    (hTuple:∀ A:ConstructionType large u x,Fintype.card (ConstructionTuple Q A)≤bound)
    (hStart:Fintype.card (ConstructionRow (fun A:ConstructionType large u x=> (mandatoryPatternMultipliers Y H A).card)
      root s t l D c (constructionWstar (fun A:ConstructionType large u x=> (mandatoryPatternMultipliers Y H A).card)))+base<k)
    (hEnd:k≤Fintype.card (ConstructionRow (fun A:ConstructionType large u x=> (actualPatternMultipliers Y H A).card)
      root s t l D c (constructionWstar (fun A:ConstructionType large u x=> (actualPatternMultipliers Y H A).card)))+base) :
    let v:=fun A:ConstructionType large u x=>(optionalPatternMultipliers Y H A).card
    ∃ P:Finset (DensityIncrement v),∃ e:DensityIncrement v,e∉P ∧
      (∀ A,|(synchronizedCount v P A:ℝ)-incrementFraction v e*(v A:ℝ)|≤1) ∧
      Fintype.card (ConstructionRow (densityTableWeights Y H P) root s t l D c
        (constructionWstar (densityTableWeights Y H P)))+base<k ∧
      k-(Fintype.card (ConstructionRow (densityTableWeights Y H P) root s t l D c
        (constructionWstar (densityTableWeights Y H P)))+base)≤bound := by
  classical
  let v:=fun A:ConstructionType large u x=>(optionalPatternMultipliers Y H A).card
  let w (n:ConstructionType large u x→ℕ):ConstructionType large u x→ℕ:=
    fun A=>(mandatoryPatternMultipliers Y H A).card+n A
  let size (n:ConstructionType large u x→ℕ):ℕ:=
    Fintype.card (ConstructionRow (w n) root s t l D c (constructionWstar (w n)))+base
  have hZero:w (fun _=>0)=(fun A=>(mandatoryPatternMultipliers Y H A).card):=by funext A;simp [w]
  have hFull:w v=(fun A=>(actualPatternMultipliers Y H A).card):=by
    funext A
    have hM:mandatoryPatternMultipliers Y H A⊆actualPatternMultipliers Y H A:=filter_subset _ _
    have hMC:=card_le_card hM
    unfold w v optionalPatternMultipliers
    rw [card_sdiff_of_subset hM]
    omega
  have h0:size (fun _=>0)<k:=by unfold size;rw [hZero];exact hStart
  have h1:k≤size v:=by unfold size;rw [hFull];exact hEnd
  have hStep (P:Finset (DensityIncrement v)) (e:DensityIncrement v) (he:e∉P) :
      size (synchronizedCount v (insert e P))≤size (synchronizedCount v P)+bound:=by
    have hW:w (synchronizedCount v (insert e P))=increaseType (w (synchronizedCount v P)) e.1:=
      densityTableWeights_insert Y H P e he
    have hNew:∀ A,(mandatoryPatternMultipliers Y H A).card ≤ increaseType (w (synchronizedCount v P)) e.1 A ∧
      increaseType (w (synchronizedCount v P)) e.1 A≤(actualPatternMultipliers Y H A).card:=by
      rw [←hW]
      exact densityTableWeights_bounds Y H (insert e P)
    have hh:=construction_size_increment (w (synchronizedCount v P)) e.1 root s t l D c (hCap _ hNew)
    have ht:=hTuple e.1
    have htR:(Fintype.card (ConstructionTuple Q e.1):ℤ)≤(bound:ℤ):=by exact_mod_cast ht
    unfold size
    rw [hW]
    have hg:0≤(((b-(constructionLast e.1).val):ℕ):ℤ)*(Fintype.card (Q (large (constructionLast e.1))):ℤ):=by positivity
    omega
  obtain ⟨P,e,he,hP,_,hLeft,hRight,hBelow,_,hGap⟩:=synchronized_crossing v size k bound h0 h1 hStep
  refine ⟨P,e,he,fun A=>synchronized_fraction_error v P e he hP hLeft hRight A,?_ ,?_⟩
  · exact hBelow
  · exact hGap

end Erdos1189
