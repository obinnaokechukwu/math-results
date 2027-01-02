module
public import Erdos1189.PhysicalTableRecovery
public import Erdos1189.ConstructionMultiplierSets
public import Erdos1189.CutoffCountingModel
public import Mathlib.Data.Fintype.BigOperators
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset
open scoped BigOperators

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)] {b h:ℕ}
  {large:Fin b↪I} {u:I→ℕ} {x:ℕ}

abbrev DensityTuple (Q:I→Type*) (large:Fin b↪I) (u:I→ℕ) (x:ℕ) :=
  Σ A:ConstructionType large u x,ConstructionTuple Q A

noncomputable def optionalPatternMultipliers (Y H:ℕ) (A:ConstructionType large u x) : Finset ℕ :=
  actualPatternMultipliers Y H A \ mandatoryPatternMultipliers Y H A

noncomputable def densityTupleChoices (Y H:ℕ) (w:ConstructionType large u x→ℕ)
    (j:DensityTuple Q large u x) : Finset (Finset ℕ) :=
  (optionalPatternMultipliers Y H j.1).powersetCard (w j.1-(mandatoryPatternMultipliers Y H j.1).card)

noncomputable def densityMandatoryModuli (Y H:ℕ) (p:ConstructionCoordinate I Q h b→ℕ) : Finset ℕ := by
  classical
  exact (univ:Finset (DensityTuple Q large u x)).biUnion fun j=>
    (mandatoryPatternMultipliers Y H j.1).image fun d=>
      (∏ i∈constructionKeySupport (.pattern j.1 j.2),p i)*d

/-- Actual tuple multiplier choices yield pairwise distinct genuine
irreducible modulus sets at the *same prescribed size and weight*.
The only conditions are the original physical construction and its
numeric roster capacities, and the mandatory harmonic mass. -/
theorem density_physical_choice_count
    (w:ConstructionType large u x→ℕ) (root:ℕ) (s:I→Fin h→ℕ)
    (t:Fin b→ℕ) (l:I→ℕ) (D:ℕ) (c:∀ a,Q a→Fin h→ℕ) (W:Fin b→ℕ)
    (Y H X V extra k:ℕ) (A O C:Finset ℕ) (γ:ℝ)
    (hY:2≤Y) (hA:A⊆(Nat.primesLE Y).erase 2)
    (hO:∀ p∈O,p.Prime ∧ Y<p ∧ p≤X) (hC:∀ p∈C,p.Prime)
    (hSC:Disjoint (concreteAuxPrimes Y O) C)
    (hSupply:∀ p∈O,p-1≤(boundedBaseDivisors Y X).card)
    (hBound:max (2^extra*Y) (Y*Y)*Y≤x) (hSq:X*X≤x) (hH:H≤X) (hV:V≤X)
    (p:ConstructionCoordinate I Q h b→ℕ) (hp:Function.Injective p) (hpC:∀ i,p i∈C)
    (hI:RowIrreducible p constructionRowSupport
      (univ:Finset (ConstructionRow w root s t l D c W)))
    (hw:∀ A,(mandatoryPatternMultipliers Y H A).card≤w A ∧
      w A≤(actualPatternMultipliers Y H A).card)
    (hRoot:(requiredRootMultipliers Y O (chosenAuxLevels Y extra A)).card≤root-b ∧
      root-b≤(boundedBaseDivisors Y X).card)
    (hCode:∀ a v,s a v-l a≤(boundedBaseDivisors Y X).card)
    (hRootSwitch:∀ i,t i-1≤(boundedBaseDivisors Y X).card)
    (hCodePrime:∀ a q v,c a q v≤(boundedBaseDivisors Y X).card)
    (hSwitchPrime:D≤(boundedBaseDivisors Y V).card)
    (hu:∀ a,0<u a) (hBin:∀ a q,p (.prime a q)≤u a)
    (hRootProd:p .root≤X) (hCodeProd:∀ a v,p (.code a v)≤X)
    (hRootSwitchProd:∀ i,p .root*p (.switch i)≤X)
    (hCodePrimeProd:∀ a q v,p (.code a v)*p (.prime a q)≤X)
    (hSwitchPrimeProd:∀ i j:Fin b,∀ q:Q (large j),p (.switch i)*p (.prime (large j) q)*V≤x)
    (hRequired:∀ d∈requiredRootMultipliers Y O (chosenAuxLevels Y extra A),d≤X)
    (hSize:Fintype.card (ConstructionRow w root s t l D c W)+
        primePowerCost (basePeriod Y)+extra+(∑ q∈A,(q-1))+(∑ q∈O,(q-1))=k)
    (hMass:(3/2-Real.log 2-γ)*Real.log (x:ℝ)≤
      (reciprocalWeight (densityMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p):ℝ)) :
    (∏ j:DensityTuple Q large u x,(optionalPatternMultipliers Y H j.1).card.choose
      (w j.1-(mandatoryPatternMultipliers Y H j.1).card))≤
      ((highCutoffRoster x γ).filter (fun S=>S.card=k)).card := by
  classical
  let E:=chosenAuxLevels Y extra A
  let baseAllowed:=actualTableMultipliers (Q:=Q) (large:=large) (u:=u) (x:=x) (h:=h) Y H X V O E
  let baseMandatory:=mandatoryTableMultipliers (Q:=Q) (large:=large) (u:=u) (x:=x) (h:=h) Y H O E
  have hCap:=actualTableMultipliers_capacity w root s t l D c W Y H X V O E hw hRoot hCode hRootSwitch hCodePrime hSwitchPrime
  have hBaseSub:=actualTableMultipliers_mandatory_subset (Q:=Q) (large:=large) (u:=u) (x:=x) (h:=h) Y H X V O E
  have hAllowed:=actualTableMultipliers_subset (Q:=Q) (large:=large) (u:=u) (x:=x) (h:=h) Y H X V O E hH hV
  have hCut:=actualTableMultiplier_cutoff Y H X V O E p hu hBin hSq
    hRootProd hCodeProd hRootSwitchProd hCodePrimeProd hSwitchPrimeProd hRequired
  let T:=DensityTuple Q large u x
  let Pick:=∀ j:T,↥(densityTupleChoices Y H w j)
  let chosen (a:Pick) (j:T):Finset ℕ:=mandatoryPatternMultipliers Y H j.1∪(a j).val
  have hSel (a:Pick) (j:T): (a j).val⊆optionalPatternMultipliers Y H j.1:=
    (mem_powersetCard.mp (a j).property).1
  have hCard (a:Pick) (j:T):(chosen a j).card=w j.1:=by
    have hd:Disjoint (mandatoryPatternMultipliers Y H j.1) (a j).val:=by
      apply disjoint_left.mpr
      intro d hd hda
      exact (mem_sdiff.mp (hSel a j hda)).2 hd
    have hc:((a j).val).card=w j.1-(mandatoryPatternMultipliers Y H j.1).card:=
      (mem_powersetCard.mp (a j).property).2
    change (mandatoryPatternMultipliers Y H j.1 ∪ (a j).val).card = w j.1
    rw [card_union_of_disjoint hd,hc]
    have hle := (hw j.1).1
    omega
  have hChosenSub (a:Pick) (j:T):chosen a j⊆actualPatternMultipliers Y H j.1:=
    union_subset (filter_subset _ _) ((hSel a j).trans sdiff_subset)
  let allowed (a:Pick):ConstructionSupportKey Q large u x h→Finset ℕ
    | .pattern A f=>chosen a ⟨A,f⟩
    | K=>baseAllowed K
  let mandatory (a:Pick):ConstructionSupportKey Q large u x h→Finset ℕ
    | .pattern A f=>chosen a ⟨A,f⟩
    | K=>baseMandatory K
  have hAS (a:Pick) (K:ConstructionSupportKey Q large u x h):allowed a K⊆baseAllowed K:=by
    cases K with
    | pattern A f=>exact hChosenSub a ⟨A,f⟩
    | root=>exact Subset.rfl
    | code=>exact Subset.rfl
    | rootSwitch=>exact Subset.rfl
    | codePrime=>exact Subset.rfl
    | switchPrime=>exact Subset.rfl
  have hMS (a:Pick) (K:ConstructionSupportKey Q large u x h):mandatory a K⊆allowed a K:=by
    cases K with
    | pattern=>exact Subset.rfl
    | root=>exact hBaseSub _
    | code=>exact hBaseSub _
    | rootSwitch=>exact hBaseSub _
    | codePrime=>exact hBaseSub _
    | switchPrime=>exact hBaseSub _
  have hAC (a:Pick) (K:ConstructionSupportKey Q large u x h):
      (mandatory a K).card≤constructionKeyMultiplicity w root s t l D c W K ∧
        constructionKeyMultiplicity w root s t l D c W K≤(allowed a K).card:=by
    cases K with
    | pattern A f=>
      change (chosen a ⟨A,f⟩).card≤w A ∧ w A≤(chosen a ⟨A,f⟩).card
      rw [hCard];exact ⟨le_rfl,le_rfl⟩
    | root=>exact hCap _
    | code=>exact hCap _
    | rootSwitch=>exact hCap _
    | codePrime=>exact hCap _
    | switchPrime=>exact hCap _
  let R:=(highCutoffRoster x γ).filter (fun S=>S.card=k)
  have realize (a:Pick):∃ U:R,∀ (j:T) d,d∈actualPatternMultipliers Y H j.1→
      ((∏ i∈constructionKeySupport (.pattern j.1 j.2),p i)*d∈U.val↔d∈chosen a j):=by
    obtain ⟨U,hUI,hUx,hUC,hM,hBack⟩:=physical_table_construction_with_recovery w root s t l D c W
      Y X x extra A O C hY hA hO hC hSC hSupply hBound hSq p hp hpC hI
      (allowed a) (mandatory a) (hMS a) (fun K=>(hAC a K).1) (fun K=>(hAC a K).2)
      (fun K=>(hAS a K).trans (hAllowed K)) (by exact Subset.rfl)
      (fun K d hd=>hCut K d (hAS a K hd))
    have hSub:densityMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p⊆U:=by
      intro n hn
      obtain ⟨j,_,hj⟩:=mem_biUnion.mp hn
      obtain ⟨d,hd,rfl⟩:=mem_image.mp hj
      exact hM (.pattern j.1 j.2) d (mem_union_left _ hd)
    have hW:=reciprocalWeight_mono hSub
    have hWR:(3/2-Real.log 2-γ)*Real.log (x:ℝ)≤(reciprocalWeight U:ℝ):=
      hMass.trans (by exact_mod_cast hW)
    have hMax:modulusMaximum U≤x:=(modulusMaximum_le_iff U x).mpr hUx
    have hUR:U∈R:=mem_filter.mpr ⟨(highCutoffRoster_spec x γ U).mpr ⟨hUI,hMax,hWR⟩,hUC.trans hSize⟩
    refine ⟨⟨U,hUR⟩,?_⟩
    intro j d hd
    constructor
    · intro hN
      exact hBack (.pattern j.1 j.2) d ((boundedBaseDivisors_mono le_rfl ((min_le_left _ _).trans hH)) hd) hN
    · exact hM (.pattern j.1 j.2) d
  let f:Pick→R:=fun a=>Classical.choose (realize a)
  have hf:Function.Injective f:=by
    intro a z he
    have hU:(f a).val=(f z).val:=congrArg Subtype.val he
    funext j
    apply Subtype.ext
    ext d
    constructor
    · intro hd
      have hopt:=hSel a j hd
      have hPerm: d∈actualPatternMultipliers Y H j.1:=(mem_sdiff.mp hopt).1
      have hn:= (Classical.choose_spec (realize a) j d hPerm).mpr (mem_union_right _ hd)
      rw [show (Classical.choose (realize a)).val=(Classical.choose (realize z)).val from hU] at hn
      have hz:= (Classical.choose_spec (realize z) j d hPerm).mp hn
      exact (mem_union.mp hz).resolve_left (mem_sdiff.mp hopt).2
    · intro hd
      have hopt:=hSel z j hd
      have hPerm: d∈actualPatternMultipliers Y H j.1:=(mem_sdiff.mp hopt).1
      have hn:= (Classical.choose_spec (realize z) j d hPerm).mpr (mem_union_right _ hd)
      rw [←show (Classical.choose (realize a)).val=(Classical.choose (realize z)).val from hU] at hn
      have ha:= (Classical.choose_spec (realize a) j d hPerm).mp hn
      exact (mem_union.mp ha).resolve_left (mem_sdiff.mp hopt).2
  have hc:=Fintype.card_le_of_injective f hf
  rw [Fintype.card_pi] at hc
  have hJ (j:T) : Fintype.card ↥(densityTupleChoices Y H w j) =
      (optionalPatternMultipliers Y H j.1).card.choose
        (w j.1-(mandatoryPatternMultipliers Y H j.1).card) := by
    rw [Fintype.card_coe,densityTupleChoices,card_powersetCard]
  simp_rw [hJ] at hc
  rw [Fintype.card_coe] at hc
  change _≤((highCutoffRoster x γ).filter (fun S=>S.card=k)).card
  exact hc

end Erdos1189
