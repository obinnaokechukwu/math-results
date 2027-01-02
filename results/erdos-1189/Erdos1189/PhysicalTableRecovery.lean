module
public import Erdos1189.PhysicalTableConstruction
public import Erdos1189.PhysicalChosenRecovery

@[expose] public section
namespace Erdos1189
open scoped BigOperators

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)] {b h:ℕ}
  {large:Fin b ↪ I} {u:I→ℕ} {x:ℕ}
variable (w:ConstructionType large u x→ℕ) (root:ℕ)
  (s:I→Fin h→ℕ) (t:Fin b→ℕ) (l:I→ℕ) (D:ℕ)
  (c:∀ a,Q a→Fin h→ℕ) (W:Fin b→ℕ)

/-- End-to-end actual arithmetic table realization with physical
available and mandatory multipliers per original support group.
The finite cardinal capacity assumptions are exact, and every
mandatory literal modulus is included in the final irreducible set. -/
theorem physical_table_construction_with_recovery
    (Y X Z extra:ℕ) (A O C:Finset ℕ)
    (hY:2≤Y) (hA:A⊆(Nat.primesLE Y).erase 2)
    (hO:∀ p∈O,p.Prime ∧ Y<p ∧ p≤X) (hC:∀ p∈C,p.Prime)
    (hSC:Disjoint (concreteAuxPrimes Y O) C)
    (hSupply:∀ p∈O,p-1≤(boundedBaseDivisors Y X).card)
    (hBound:max (2^extra*Y) (Y*Y)*Y≤Z) (hSq:X*X≤Z)
    (p:ConstructionCoordinate I Q h b→ℕ) (hp:Function.Injective p)
    (hpC:∀ i,p i∈C)
    (hI:RowIrreducible p constructionRowSupport
      (Finset.univ:Finset (ConstructionRow w root s t l D c W)))
    (allowed mandatory:ConstructionSupportKey Q large u x h→Finset ℕ)
    (hSub:∀ K,mandatory K⊆allowed K)
    (hLo:∀ K,(mandatory K).card≤constructionKeyMultiplicity w root s t l D c W K)
    (hHi:∀ K,constructionKeyMultiplicity w root s t l D c W K≤(allowed K).card)
    (hAllowed:∀ K,allowed K⊆boundedBaseDivisors Y X∪requiredRootMultipliers Y O (chosenAuxLevels Y extra A))
    (hRoot:requiredRootMultipliers Y O (chosenAuxLevels Y extra A)⊆mandatory .root)
    (hCutoff:∀ K d,d∈allowed K→(∏ i∈constructionKeySupport K,p i)*d≤Z) :
    ∃ U:Finset ℕ,Irreducible U ∧ (∀ n∈U,n≤Z) ∧
      U.card=Fintype.card (ConstructionRow w root s t l D c W)+
        primePowerCost (basePeriod Y)+extra+
        (∑ q∈A,(q-1))+(∑ q∈O,(q-1)) ∧
      (∀ K q,q∈mandatory K→(∏ i∈constructionKeySupport K,p i)*q∈U) ∧
      (∀ K q,q∈boundedBaseDivisors Y X→
        (∏ i∈constructionKeySupport K,p i)*q∈U→q∈allowed K) := by
  classical
  obtain ⟨d,hd,hUnique,hMandatory⟩:=choose_construction_table_multipliers w root s t l D c W
    allowed mandatory hSub hLo hHi
  have hRootD:requiredRootMultipliers Y O (chosenAuxLevels Y extra A)⊆
      (Finset.univ:Finset (ConstructionRow w root s t l D c W)).image d:=by
    intro q hq
    obtain ⟨r,hr,he⟩:=hMandatory .root q (hRoot hq)
    exact Finset.mem_image.mpr ⟨r,Finset.mem_univ _,he⟩
  have hN : ∀ r:ConstructionRow w root s t l D c W,
      r∈Finset.univ→(constructionRowSupport r).Nonempty:=by
    intro r _
    rw [constructionRowKey_support]
    exact constructionKeySupport_nonempty _
  have hTB:∀ r:ConstructionRow w root s t l D c W,r∈Finset.univ→
      (∏ i∈constructionRowSupport r,p i)*d r≤Z:=by
    intro r _
    rw [constructionRowKey_support]
    exact hCutoff _ _ (hd r)
  obtain ⟨U,hUI,hUZ,hUC,hUT,hRecover⟩:=physical_chosen_construction_with_recovery Y X Z extra A O C hY hA hO hC hSC
    hSupply hBound hSq p hp hpC constructionRowSupport Finset.univ hI d
    (fun r=>hAllowed _ (hd r)) hUnique hN hRootD hTB
  refine ⟨U,hUI,hUZ,by simpa using hUC,?_ ,?_⟩
  · intro K q hq
    obtain ⟨r,hr,hq'⟩:=hMandatory K q hq
    have h:=hUT r (Finset.mem_univ _)
    rw [constructionRowKey_support,hr,hq'] at h
    exact h
  · intro K q hq hU
    have hPos:0<q:=(Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hFactors:q.primeFactors⊆concreteAuxPrimes Y O:=by
      intro p hp
      exact Finset.mem_union_left _ (Nat.mem_primesLE.mpr
        ⟨boundedBaseDivisors_prime_le hq hp,Nat.prime_of_mem_primeFactors hp⟩)
    obtain ⟨r,_,hr,hq'⟩:=(hRecover (constructionKeySupport K) q
      (constructionKeySupport_nonempty K) hPos hFactors).mp hU
    have hk:(constructionRowKeyEquiv w root s t l D c W r).1=K:=constructionKeySupport_injective
      ((constructionRowKey_support w root s t l D c W r).symm.trans hr)
    have hA:=hd r
    rw [hk,hq'] at hA
    exact hA

end Erdos1189
