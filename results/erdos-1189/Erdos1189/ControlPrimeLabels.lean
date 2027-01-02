module
public import Erdos1189.ControlPrimeCapacity
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace Erdos1189
open Finset Filter
open scoped Topology

noncomputable def controlLabelEmbedding (A:Type*) [Fintype A] (B:Finset ℕ)
    (h:Fintype.card A≤B.card) : A↪↥B :=
  (Fintype.equivFin A).toEmbedding.trans
    ((Fin.castLEEmb (show Fintype.card A≤Fintype.card ↥B by simpa using h)).trans
      (Fintype.equivFin ↥B).symm.toEmbedding)

theorem control_sum_injective {A B C:Type*} (f:A→C) (g:B→C)
    (hf:Function.Injective f) (hg:Function.Injective g) (hfg:∀ a b,f a≠g b) :
    Function.Injective (Sum.elim f g) := by
  intro a b h
  rcases a with a|a <;> rcases b with b|b
  · exact congrArg Sum.inl (hf h)
  · exact False.elim (hfg a b h)
  · exact False.elim (hfg b a h.symm)
  · exact congrArg Sum.inr (hg h)

/-- Select literal distinct primes for every exact physical coordinate.
Both root/code and switches are in their designated reserve; actual
retained prime labels are used unchanged. -/
theorem actual_control_prime_labels (P:PrimeBinParameters) (x a₀ a₁:ℝ) (L:List ℝ)
    (hR:P.reserve=actualBinReserve x a₀ a₁ L)
    (h1:1+Fintype.card (RetainedPrimeBin P)*P.h≤(optionalBand (x^a₀)).card)
    (h2:(retainedLargeIndex P).card≤(optionalBand (x^a₁)).card)
    (hd:Disjoint (optionalBand (x^a₀)) (optionalBand (x^a₁))) :
    ∃ p:ConstructionCoordinate (RetainedPrimeBin P) (RetainedPrimeCode P) P.h (retainedLargeIndex P).card→ℕ,
      Function.Injective p ∧ p .root∈optionalBand (x^a₀) ∧
      (∀ a v,p (.code a v)∈optionalBand (x^a₀)) ∧
      (∀ i,p (.switch i)∈optionalBand (x^a₁)) ∧
      (∀ a q,p (.prime a q)=retainedPrimeLabel P a q) := by
  classical
  let A:=Unit⊕(RetainedPrimeBin P×Fin P.h)
  let B:=Fin (retainedLargeIndex P).card
  let C:=Σ a:RetainedPrimeBin P,RetainedPrimeCode P a
  let f:A↪↥(optionalBand (x^a₀)):=controlLabelEmbedding A _ (by simpa [A,Fintype.card_sum,Fintype.card_prod] using h1)
  let g:B↪↥(optionalBand (x^a₁)):=controlLabelEmbedding B _ (by simpa [B] using h2)
  let f' (i:A):ℕ:=(f i).val
  let g' (i:B):ℕ:=(g i).val
  let r (j:C):ℕ:=retainedPrimeLabel P j.1 j.2
  have hf:Function.Injective f':=fun i j he=>f.injective (Subtype.ext he)
  have hg:Function.Injective g':=fun i j he=>g.injective (Subtype.ext he)
  have hr:Function.Injective r:=retainedPrimeLabel_inj P
  have hrR (j:C):r j∉P.reserve:=
    (rawPrimeBin_prime_range P j.1.val (roundedBin_subset _ _ _ (retainedPrimeLabel_mem P j.1 j.2))).2.1
  have hfR (i:A):f' i∈P.reserve:=by
    rw [hR,actualBinReserve]
    exact mem_union_left _ (mem_union_left _ (f i).property)
  have hgR (i:B):g' i∈P.reserve:=by
    rw [hR,actualBinReserve]
    exact mem_union_left _ (mem_union_right _ (g i).property)
  have hfg (i:A) (j:B):f' i≠g' j:=by
    intro he
    have hmem:g' j∈optionalBand (x^a₁):=(g j).property
    rw [←he] at hmem
    exact disjoint_left.mp hd (f i).property hmem
  have hfr (i:A) (j:C):f' i≠r j:=fun he=>hrR j (he ▸ hfR i)
  have hgr (i:B) (j:C):g' i≠r j:=fun he=>hrR j (he ▸ hgR i)
  let F:A⊕(B⊕C)→ℕ:=Sum.elim f' (Sum.elim g' r)
  have hF:Function.Injective F:=control_sum_injective f' (Sum.elim g' r) hf
    (control_sum_injective g' r hg hr hgr) (fun i j=>by rcases j with j|j;exact hfg i j;exact hfr i j)
  let E:ConstructionCoordinate (RetainedPrimeBin P) (RetainedPrimeCode P) P.h (retainedLargeIndex P).card≃A⊕(B⊕C):=
    constructionCoordinateEquiv.trans (Equiv.sumAssoc _ _ _).symm
  let p:=F∘E
  exact ⟨p,hF.comp E.injective,(f (.inl ())).property,(fun a v=>(f (.inr (a,v))).property),
    (fun i=>(g i).property),fun _ _=>rfl⟩

end Erdos1189
