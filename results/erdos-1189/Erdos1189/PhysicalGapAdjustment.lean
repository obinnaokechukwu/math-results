module
public import Erdos1189.PhysicalTableCutoff
public import Erdos1189.ActualPatternTrace
public import Erdos1189.MainOptionalEnvironment
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter
open scoped BigOperators Topology

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)] {b h:ℕ}
  {large:Fin b↪I} {u:I→ℕ}

/-- Manuscript Lemma 8.2 with actual distinct bounded moduli:
for every fixed admissible irreducible original control table,
all optional increments through z/(8 log² z) are realized.
The optional environment is chosen once before the table or
gap. The remaining premises are the original table capacity
and cutoff conditions, not any optional extension assumption. -/
theorem physical_gap_adjustment (δ:ℝ) (forbidden:Finset ℝ)
    (hδ:0<δ) (hδ':δ<1/4) :
    ∃ L:List ℝ,ValidReservedChain δ L ∧ (∀ d∈L,d∉forbidden) ∧
    ∀ᶠ z:ℝ in atTop,
      let Y:=⌊z^δ⌋₊
      let X:=⌊z^(1/2:ℝ)⌋₊
      let x:=⌊z⌋₊
      let reserved:=(reservedPrimeLabels z L).toFinset
      ∀ (H V:ℕ) (C:Finset ℕ) (p:ConstructionCoordinate I Q h b→ℕ)
        (w:ConstructionType large u x→ℕ) (root:ℕ)
        (s:I→Fin h→ℕ) (t:Fin b→ℕ) (l:I→ℕ) (D:ℕ)
        (c:∀a,Q a→Fin h→ℕ) (W:Fin b→ℕ),
        (∀ p∈C,p.Prime)→Disjoint (Nat.primesLE Y∪reserved) C→
        Function.Injective p→(∀ i,p i∈C)→
        RowIrreducible p constructionRowSupport
          (Finset.univ:Finset (ConstructionRow w root s t l D c W))→
        H≤X→V≤X→
        (∀ A,actualMandatoryCount Y H A≤w A ∧ w A≤actualFullCount Y H A)→
        (Y+1≤root-b ∧ root-b≤(boundedBaseDivisors Y X).card)→
        (∀ a v,s a v-l a≤(boundedBaseDivisors Y X).card)→
        (∀ i,t i-1≤(boundedBaseDivisors Y X).card)→
        (∀ a q v,c a q v≤(boundedBaseDivisors Y X).card)→
        D≤(boundedBaseDivisors Y V).card→
        (∀ a,0<u a)→(∀ a q,p (.prime a q)≤u a)→
        p .root≤X→(∀ a v,p (.code a v)≤X)→
        (∀ i,p .root*p (.switch i)≤X)→
        (∀ a q v,p (.code a v)*p (.prime a q)≤X)→
        (∀ i j:Fin b,∀ q:Q (large j),p (.switch i)*p (.prime (large j) q)*V≤x)→
        ∀ gap:ℕ,(gap:ℝ)≤z/(8*(Real.log z)^2)→
        ∃ U:Finset ℕ,Irreducible U ∧ (∀ n∈U,n≤x) ∧
          U.card=Fintype.card (ConstructionRow w root s t l D c W)+
            primePowerCost (basePeriod Y)+gap ∧
          (∀ (A:ConstructionType large u x) (f:ConstructionTuple Q A) d,
            d∈mandatoryPatternMultipliers Y H A→
            (∏ i∈constructionKeySupport (h:=h) (.pattern A f),p i)*d∈U) := by
  obtain ⟨L,hL,hF,J,hEvent⟩:=main_optional_environment δ forbidden hδ hδ'
  refine ⟨L,hL,hF,?_⟩
  filter_upwards [hEvent] with z hz
  dsimp only at hz ⊢
  obtain ⟨hY,hReserved,hBound,hSq,hRequired,_hPow,hAdjust⟩:=hz
  intro H V C p w root s t l D c W hC hSC hp hpC hI hH hV hw hRoot hCode
    hRootSwitch hCodePrime hSwitchPrime hu hBin hRootProd hCodeProd
    hRootSwitchProd hCodePrimeProd hSwitchPrimeProd gap hg
  obtain ⟨extra,he,A,O,hA,hO,hGap⟩:=hAdjust gap hg
  have hSC':Disjoint (concreteAuxPrimes ⌊z^δ⌋₊ O) C:=by
    apply Finset.disjoint_left.mpr
    intro q hq hqC
    apply Finset.disjoint_left.mp hSC _ hqC
    rcases Finset.mem_union.mp hq with h|h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (hO h)
  have hRoot':(requiredRootMultipliers ⌊z^δ⌋₊ O
      (chosenAuxLevels ⌊z^δ⌋₊ extra A)).card≤root-b ∧
      root-b≤(boundedBaseDivisors ⌊z^δ⌋₊ ⌊z^(1/2:ℝ)⌋₊).card:=
    ⟨(requiredRoot_card_le_Y _ _ _).trans hRoot.1,hRoot.2⟩
  obtain ⟨U,hUI,hUX,hUC,hM⟩:=physical_table_with_actual_multipliers
    w root s t l D c W ⌊z^δ⌋₊ H ⌊z^(1/2:ℝ)⌋₊ V extra A O C hY hA
    (fun q hq=>let h:=hReserved q (hO hq);⟨h.1,h.2.1,h.2.2.1⟩)
    hC hSC' (fun q hq=>(hReserved q (hO hq)).2.2.2)
    (hBound extra he) hSq hH hV p hp hpC hI hw hRoot'
    hCode hRootSwitch hCodePrime hSwitchPrime hu hBin
    hRootProd hCodeProd hRootSwitchProd hCodePrimeProd hSwitchPrimeProd
    (hRequired extra he A O hO)
  exact ⟨U,hUI,hUX,by omega,hM⟩

end Erdos1189
