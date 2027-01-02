module
public import Erdos1189.ConstructionMultiplierSets

@[expose] public section
namespace Erdos1189
open scoped BigOperators

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
  {b h:ℕ} {large:Fin b↪I} {u:I→ℕ} {x:ℕ}
variable (w:ConstructionType large u x→ℕ) (root:ℕ)
  (s:I→Fin h→ℕ) (t:Fin b→ℕ) (l:I→ℕ) (D:ℕ)
  (c:∀a,Q a→Fin h→ℕ) (W:Fin b→ℕ)

/-- Final physical construction from the exact manuscript table and
literal multiplier rosters at the three designated cutoffs.
All remaining premises are numerical count/scale conditions and
the actual control-table irreducibility. -/
theorem physical_table_with_actual_multipliers
    (Y H X V extra:ℕ) (A O C:Finset ℕ)
    (hY:2≤Y) (hA:A⊆(Nat.primesLE Y).erase 2)
    (hO:∀ p∈O,p.Prime ∧ Y<p ∧ p≤X) (hC:∀ p∈C,p.Prime)
    (hSC:Disjoint (concreteAuxPrimes Y O) C)
    (hSupply:∀ p∈O,p-1≤(boundedBaseDivisors Y X).card)
    (hBound:max (2^extra*Y) (Y*Y)*Y≤x) (hSq:X*X≤x)
    (hH:H≤X) (hV:V≤X)
    (p:ConstructionCoordinate I Q h b→ℕ) (hp:Function.Injective p)
    (hpC:∀ i,p i∈C)
    (hI:RowIrreducible p constructionRowSupport
      (Finset.univ:Finset (ConstructionRow w root s t l D c W)))
    (hw:∀ K,(mandatoryPatternMultipliers Y H K).card≤w K ∧
      w K≤(actualPatternMultipliers Y H K).card)
    (hRoot:(requiredRootMultipliers Y O (chosenAuxLevels Y extra A)).card≤root-b ∧
      root-b≤(boundedBaseDivisors Y X).card)
    (hCode:∀ a v,s a v-l a≤(boundedBaseDivisors Y X).card)
    (hRootSwitch:∀ i,t i-1≤(boundedBaseDivisors Y X).card)
    (hCodePrime:∀ a q v,c a q v≤(boundedBaseDivisors Y X).card)
    (hSwitchPrime:D≤(boundedBaseDivisors Y V).card)
    (hu:∀ a,0<u a)
    (hBin:∀ a q,p (.prime a q)≤u a)
    (hRootProd:p .root≤X) (hCodeProd:∀ a v,p (.code a v)≤X)
    (hRootSwitchProd:∀ i,p .root*p (.switch i)≤X)
    (hCodePrimeProd:∀ a q v,p (.code a v)*p (.prime a q)≤X)
    (hSwitchPrimeProd:∀ i j:Fin b,∀ q:Q (large j),p (.switch i)*p (.prime (large j) q)*V≤x)
    (hRequired:∀ d∈requiredRootMultipliers Y O (chosenAuxLevels Y extra A),d≤X) :
    ∃ U:Finset ℕ,Irreducible U ∧ (∀ n∈U,n≤x) ∧
      U.card=Fintype.card (ConstructionRow w root s t l D c W)+
        primePowerCost (basePeriod Y)+extra+
        (∑ q∈A,(q-1))+(∑ q∈O,(q-1)) ∧
      (∀ (K:ConstructionType large u x) (f:ConstructionTuple Q K) d,
        d∈mandatoryPatternMultipliers Y H K→
        (∏ i∈constructionKeySupport (h:=h) (.pattern K f),p i)*d∈U) := by
  let E:=chosenAuxLevels Y extra A
  let allowed:=actualTableMultipliers (Q:=Q) (large:=large) (u:=u) (x:=x) (h:=h) Y H X V O E
  let mandatory:=mandatoryTableMultipliers (Q:=Q) (large:=large) (u:=u) (x:=x) (h:=h) Y H O E
  have hCap:=actualTableMultipliers_capacity w root s t l D c W Y H X V O E hw hRoot hCode hRootSwitch hCodePrime hSwitchPrime
  have hAllowed:=actualTableMultipliers_subset (Q:=Q) (large:=large) (u:=u) (x:=x) (h:=h) Y H X V O E hH hV
  have hCut:=actualTableMultiplier_cutoff Y H X V O E p hu hBin hSq
    hRootProd hCodeProd hRootSwitchProd hCodePrimeProd hSwitchPrimeProd hRequired
  obtain ⟨U,hUI,hUX,hCard,hMandatory⟩:=physical_table_construction w root s t l D c W
    Y X x extra A O C hY hA hO hC hSC hSupply hBound hSq p hp hpC hI
    allowed mandatory (actualTableMultipliers_mandatory_subset Y H X V O E)
    (fun K=>(hCap K).1) (fun K=>(hCap K).2) hAllowed (by exact Finset.Subset.rfl) hCut
  refine ⟨U,hUI,hUX,hCard,?_⟩
  intro K f d hd
  exact hMandatory (.pattern K f) d hd

end Erdos1189
