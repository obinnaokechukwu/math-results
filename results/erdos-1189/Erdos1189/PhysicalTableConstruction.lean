module
public import Erdos1189.ConstructionSupportFibers
public import Erdos1189.PhysicalChosenConstruction
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace Erdos1189
open scoped BigOperators

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)] {b h:ℕ}
  {large:Fin b ↪ I} {u:I→ℕ} {x:ℕ}
variable (w:ConstructionType large u x→ℕ) (root:ℕ)
  (s:I→Fin h→ℕ) (t:Fin b→ℕ) (l:I→ℕ) (D:ℕ)
  (c:∀ a,Q a→Fin h→ℕ) (W:Fin b→ℕ)

omit [Fintype I] [∀ a,Fintype (Q a)] in
theorem constructionKeySupport_nonempty (K:ConstructionSupportKey Q large u x h) :
    (constructionKeySupport K).Nonempty := by
  by_contra hn
  have he:=Finset.not_nonempty_iff_eq_empty.mp hn
  have hKind:=constructionKeySupport_kinds K
  rw [he,Finset.image_empty] at hKind
  cases K <;> simp only [constructionKeyKinds] at hKind <;>
    first | exact (Finset.singleton_nonempty _).ne_empty hKind.symm
          | exact (Finset.insert_nonempty _ _).ne_empty hKind.symm

omit [Fintype I] [∀ a,Fintype (Q a)] in
/-- Choose actual distinct multipliers for the physical six-block
table, retaining all prescribed mandatory multipliers for every
support key. The support multiplicities are the proved original
table multiplicities. -/
theorem choose_construction_table_multipliers
    (allowed mandatory:ConstructionSupportKey Q large u x h→Finset ℕ)
    (hSub:∀ K,mandatory K⊆allowed K)
    (hLo:∀ K,(mandatory K).card≤constructionKeyMultiplicity w root s t l D c W K)
    (hHi:∀ K,constructionKeyMultiplicity w root s t l D c W K≤(allowed K).card) :
    ∃ d:ConstructionRow w root s t l D c W→ℕ,
      (∀ r,d r∈allowed (constructionRowKeyEquiv w root s t l D c W r).1) ∧
      (∀ a b,constructionRowSupport a=constructionRowSupport b→d a=d b→a=b) ∧
      (∀ K q,q∈mandatory K→∃ r,(constructionRowKeyEquiv w root s t l D c W r).1=K ∧ d r=q) := by
  classical
  let E:=constructionRowKeyEquiv w root s t l D c W
  have hEach (K:ConstructionSupportKey Q large u x h) : ∃ T:Finset ℕ,
      mandatory K⊆T ∧ T⊆allowed K ∧ T.card=constructionKeyMultiplicity w root s t l D c W K :=
    extend_mandatory_multipliers (allowed K) (mandatory K) _ (hSub K) (hLo K) (hHi K)
  let T (K:ConstructionSupportKey Q large u x h):Finset ℕ:=Classical.choose (hEach K)
  have hT (K:ConstructionSupportKey Q large u x h) :
      mandatory K⊆T K ∧ T K⊆allowed K ∧ (T K).card=constructionKeyMultiplicity w root s t l D c W K :=
    Classical.choose_spec (hEach K)
  let F (K:ConstructionSupportKey Q large u x h) :
      Fin (constructionKeyMultiplicity w root s t l D c W K)≃↥(T K):=
    Fintype.equivOfCardEq (by simp [(hT K).2.2])
  let d (r:ConstructionRow w root s t l D c W):ℕ:=(F (E r).1 (E r).2).val
  refine ⟨d,?_ ,?_ ,?_⟩
  · intro r
    exact (hT (E r).1).2.1 (F (E r).1 (E r).2).property
  · intro a b hS hD
    have hkey:(E a).1=(E b).1:=constructionKeySupport_injective
      ((constructionRowKey_support w root s t l D c W a).symm.trans
        (hS.trans (constructionRowKey_support w root s t l D c W b)))
    apply E.injective
    rcases ha:E a with ⟨K,k⟩
    rcases hb:E b with ⟨L,j⟩
    rw [ha,hb] at hkey
    unfold d at hD
    rw [ha,hb] at hD
    change K=L at hkey
    change (F K k).val=(F L j).val at hD
    subst L
    have hkj:k=j:=(F K).injective (Subtype.ext hD)
    subst j
    rfl
  · intro K q hq
    let k:Fin (constructionKeyMultiplicity w root s t l D c W K):=
      (F K).symm ⟨q,(hT K).1 hq⟩
    let r:=E.symm ⟨K,k⟩
    have hr:E r=⟨K,k⟩:=E.apply_symm_apply _
    refine ⟨r,congrArg Sigma.fst hr,?_⟩
    unfold d
    rw [hr]
    exact congrArg Subtype.val ((F K).apply_symm_apply ⟨q,(hT K).1 hq⟩)

/-- End-to-end actual arithmetic table realization with physical
available and mandatory multipliers per original support group.
The finite cardinal capacity assumptions are exact, and every
mandatory literal modulus is included in the final irreducible set. -/
theorem physical_table_construction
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
      (∀ K q,q∈mandatory K→(∏ i∈constructionKeySupport K,p i)*q∈U) := by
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
  obtain ⟨U,hUI,hUZ,hUC,hUT⟩:=physical_chosen_construction Y X Z extra A O C hY hA hO hC hSC
    hSupply hBound hSq p hp hpC constructionRowSupport Finset.univ hI d
    (fun r=>hAllowed _ (hd r)) hUnique hN hRootD hTB
  refine ⟨U,hUI,hUZ,by simpa using hUC,?_⟩
  intro K q hq
  obtain ⟨r,hr,hq'⟩:=hMandatory K q hq
  have h:=hUT r (Finset.mem_univ _)
  rw [constructionRowKey_support,hr,hq'] at h
  exact h

end Erdos1189
