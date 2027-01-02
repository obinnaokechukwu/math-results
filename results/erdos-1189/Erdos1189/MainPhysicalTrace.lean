module
public import Erdos1189.PhysicalTableCutoff
public import Erdos1189.ConstructionStepBound
public import Erdos1189.SelectedOptionalSets
public import Erdos1189.RootMultiplierBounds
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
  {b h:ℕ} {large:Fin b↪I} {u:I→ℕ} {x:ℕ}

/-- Exact physical construction size before optional digits,
including all base prime-power ending rows. -/
noncomputable def constructionSizeWithBase
    (Y:ℕ) (w:ConstructionType large u x→ℕ) (root:ℕ)
    (s:I→Fin h→ℕ) (t:Fin b→ℕ) (l:I→ℕ) (D:ℕ)
    (c:∀a,Q a→Fin h→ℕ) : ℕ :=
    Fintype.card (ConstructionRow w root s t l D c (constructionWstar w))+
      primePowerCost (basePeriod Y)

/-- Actual first-crossing construction at a fixed scale. The
input trace is the original finite multiplicity vector, and each
step is a literal one-copy increment at one original type.
The true signed size formula yields a bound on positive steps;
the actual selectable optional prime sets fill the gap and the
physical table realization proves genuine integer irreducibility,
exact size, cutoff, and all mandatory pattern products.

The numerical hypotheses are precisely the independently proved
prime supplies, bin and control capacities, and optional-band
scale bounds of the manuscript. -/
theorem main_physical_from_trace
    (Y H X V J:ℕ) (reserved:Finset ℕ) (C:Finset ℕ)
    (hY:2≤Y) (hC:∀ p∈C,p.Prime)
    (hSC:Disjoint (Nat.primesLE Y∪reserved) C)
    (hReserved:∀ p∈reserved,p.Prime ∧ Y<p ∧ p≤X ∧
      p-1≤(boundedBaseDivisors Y X).card)
    (hBound:∀ extra≤J,max (2^extra*Y) (Y*Y)*Y≤x)
    (hSq:X*X≤x) (hH:H≤X) (hV:V≤X)
    (hRequired:∀ extra≤J,∀ A O:Finset ℕ,O⊆reserved→
      ∀ d∈requiredRootMultipliers Y O (chosenAuxLevels Y extra A),d≤X)
    (p:ConstructionCoordinate I Q h b→ℕ) (hp:Function.Injective p)
    (hpC:∀ i,p i∈C)
    (root:ℕ) (s:I→Fin h→ℕ) (t:Fin b→ℕ) (l:I→ℕ) (D:ℕ)
    (c:∀a,Q a→Fin h→ℕ)
    (hRoot:Y+1≤root-b ∧ root-b≤(boundedBaseDivisors Y X).card)
    (hCode:∀ a v,s a v-l a≤(boundedBaseDivisors Y X).card)
    (hRootSwitch:∀ i,t i-1≤(boundedBaseDivisors Y X).card)
    (hCodePrime:∀ a q v,c a q v≤(boundedBaseDivisors Y X).card)
    (hSwitchPrime:D≤(boundedBaseDivisors Y V).card)
    (hu:∀ a,0<u a) (hBin:∀ a q,p (.prime a q)≤u a)
    (hRootProd:p .root≤X) (hCodeProd:∀ a v,p (.code a v)≤X)
    (hRootSwitchProd:∀ i,p .root*p (.switch i)≤X)
    (hCodePrimeProd:∀ a q v,p (.code a v)*p (.prime a q)≤X)
    (hSwitchPrimeProd:∀ i j:Fin b,∀ q:Q (large j),p (.switch i)*p (.prime (large j) q)*V≤x)
    (w:ℕ→ConstructionType large u x→ℕ) (n k:ℕ) (B:ℝ) (hB:0≤B)
    (hStep:∀ i<n,∃ A,w (i+1)=increaseType (w i) A)
    (hCap:∀ i≤n,∀ j,constructionWstar (w i) j+1≤D)
    (hTuple:∀ A:ConstructionType large u x,(Fintype.card (ConstructionTuple Q A):ℝ)≤B)
    (hStart:constructionSizeWithBase (Q:=Q) Y (w 0) root s t l D c<k)
    (hEnd:k≤constructionSizeWithBase (Q:=Q) Y (w n) root s t l D c)
    (hI:∀ i≤n,RowIrreducible p constructionRowSupport
      (Finset.univ:Finset (ConstructionRow (w i) root s t l D c (constructionWstar (w i)))))
    (hw:∀ i≤n,∀ A,(mandatoryPatternMultipliers Y H A).card≤w i A ∧
      w i A≤(actualPatternMultipliers Y H A).card)
    (hAdjust:∀ gap:ℕ,(gap:ℝ)≤B→
      ∃ extra≤J,∃ A O:Finset ℕ,A⊆oddPrimeExtras Y ∧ O⊆reserved ∧
        extra+(∑ p∈A,(p-1))+(∑ p∈O,(p-1))=gap) :
    ∃ U:Finset ℕ,Irreducible U ∧ (∀ m∈U,m≤x) ∧ U.card=k ∧
      ∀ (A:ConstructionType large u x) (f:ConstructionTuple Q A) d,
        d∈mandatoryPatternMultipliers Y H A→
        (∏ i∈constructionKeySupport (h:=h) (.pattern A f),p i)*d∈U := by
  let size (i:ℕ):ℕ:=constructionSizeWithBase (Q:=Q) Y (w i) root s t l D c
  have hs (i:ℕ) (hi:i<n) : (size (i+1):ℝ)≤size i+B := by
    obtain ⟨A,hA⟩:=hStep i hi
    have hcap:∀ j,constructionWstar (increaseType (w i) A) j+1≤D:=by
      rw [←hA]
      exact hCap (i+1) (by omega)
    have hh:=construction_size_positive_bound (Q:=Q) (w i) A root s t l D c hcap B (hTuple A)
    unfold size constructionSizeWithBase
    rw [hA]
    push_cast
    linarith
  obtain ⟨i,hi,hbelow,habove,hgap⟩:=first_size_crossing_real size n k B hB hStart hEnd hs
  obtain ⟨extra,he,A,O,hA,hO,hcost⟩:=hAdjust (k-size i) hgap
  have hSC':Disjoint (concreteAuxPrimes Y O) C:=by
    apply Finset.disjoint_left.mpr
    intro q hq hqC
    apply Finset.disjoint_left.mp hSC _ hqC
    rcases Finset.mem_union.mp hq with h|h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (hO h)
  have hO':∀ q∈O,q.Prime ∧ Y<q ∧ q≤X:=fun q hq=>
    let h:=hReserved q (hO hq)
    ⟨h.1,h.2.1,h.2.2.1⟩
  have hSupply:∀ q∈O,q-1≤(boundedBaseDivisors Y X).card:=fun q hq=>(hReserved q (hO hq)).2.2.2
  have hRoot':(requiredRootMultipliers Y O (chosenAuxLevels Y extra A)).card≤root-b ∧
      root-b≤(boundedBaseDivisors Y X).card:=
    ⟨(requiredRoot_card_le_Y Y O _).trans hRoot.1,hRoot.2⟩
  obtain ⟨U,hUI,hUX,hCard,hMandatory⟩:=
    physical_table_with_actual_multipliers (Q:=Q) (w i) root s t l D c (constructionWstar (w i))
      Y H X V extra A O C hY hA hO' hC hSC' hSupply (hBound extra he)
      hSq hH hV p hp hpC (hI i (by omega)) (hw i (by omega)) hRoot' hCode hRootSwitch
      hCodePrime hSwitchPrime hu hBin hRootProd hCodeProd hRootSwitchProd hCodePrimeProd hSwitchPrimeProd
      (hRequired extra he A O hO)
  refine ⟨U,hUI,hUX,?_ ,hMandatory⟩
  have hsize : size i=Fintype.card (ConstructionRow (w i) root s t l D c (constructionWstar (w i)))+
        primePowerCost (basePeriod Y):=rfl
  rw [←hsize] at hCard
  omega

end Erdos1189
