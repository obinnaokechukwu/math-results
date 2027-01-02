module
public import Erdos1189.MainPhysicalFromSupply
public import Erdos1189.SupplyTableCardBridge
public import Erdos1189.FixedSizeTail
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
  {b h:ℕ} {large:Fin b↪I} {u:I→ℕ} {x:ℕ}

/-- At a fixed scale, actual rich supply count/mass and true
nonpattern overhead give the exact simultaneous cardinality and
reciprocal lower bound for every interior integer k. This is the
literal finite-step assertion needed by DenseConstruction. -/
theorem rich_physical_dense_step
    (Y H X V J:ℕ) (reserved:Finset ℕ) (C:Finset ℕ)
    (hY:2≤Y) (hC:∀ p∈C,p.Prime)
    (hSC:Disjoint (Nat.primesLE Y∪reserved) C)
    (hReserved:∀ p∈reserved,p.Prime ∧ Y<p ∧ p≤X ∧
      p-1≤(boundedBaseDivisors Y X).card)
    (hBound:∀ extra≤J,max (2^extra*Y) (Y*Y)*Y≤x)
    (hSq:X*X≤x) (hH:1≤H) (hHX:H≤X) (hV:V≤X)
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
    (ε B:ℝ) (hB:0≤B)
    (hFull:∀ j,constructionWstar (actualFullCount (large:=large) (u:=u) (x:=x) Y H) j+1≤D)
    (hTuple:∀ A:ConstructionType large u x,(Fintype.card (ConstructionTuple Q A):ℝ)≤B)
    (hSmall:((supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p).card:ℝ)+
      (Fintype.card (ConstructionControl large root s t l D c
        (constructionWstar (actualMandatoryCount (large:=large) (u:=u) (x:=x) Y H))):ℝ)+
        primePowerCost (basePeriod Y) < ε*(x:ℝ))
    (hLarge:(1-Real.log 2-ε)*(x:ℝ)≤
      ((supplyFullModuli (large:=large) (u:=u) (x:=x) Y H p).card:ℝ))
    (hMass:(3/2-Real.log 2-ε)*Real.log (x:ℝ)≤
      reciprocalMass (supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p))
    (hI:∀ w:ConstructionType large u x→ℕ,
      (∀ A,0<w A ∧ actualMandatoryCount Y H A≤w A ∧ w A≤actualFullCount Y H A) →
      (∀ j,constructionWstar w j+1≤D) →
      RowIrreducible p constructionRowSupport
        (Finset.univ:Finset (ConstructionRow w root s t l D c (constructionWstar w))))
    (hAdjust:∀ gap:ℕ,(gap:ℝ)≤B→
      ∃ extra≤J,∃ A O:Finset ℕ,A⊆oddPrimeExtras Y ∧ O⊆reserved ∧
        extra+(∑ p∈A,(p-1))+(∑ p∈O,(p-1))=gap) :
    ∀ k:ℕ,ε*(x:ℝ)≤(k:ℝ)→(k:ℝ)≤(1-Real.log 2-ε)*(x:ℝ)→
    ∃ U:Finset ℕ,Irreducible U∧U.card=k∧(∀ m∈U,m≤x)∧
      (3/2-Real.log 2-ε)*Real.log (x:ℝ)≤(reciprocalWeight U:ℝ) := by
  classical
  intro k hkLo hkHi
  have hPrime:∀ i,(p i).Prime:=fun i=>hC _ (hpC i)
  have hpY:∀ i,Y<p i:=by
    intro i
    by_contra hn
    have hh:p i∈Nat.primesLE Y:=Nat.mem_primesLE.mpr ⟨by omega,hPrime i⟩
    exact Finset.disjoint_left.mp hSC (Finset.mem_union_left _ hh) (hpC i)
  have hMandCard:=supplyMandatoryModuli_card_exact (large:=large) (u:=u) (x:=x) Y H p hp hPrime hpY
  have hFullCard:=supplyFullModuli_card_exact (large:=large) (u:=u) (x:=x) Y H p hp hPrime hpY
  have hStart:constructionSizeWithBase (Q:=Q) Y
      (actualMandatoryCount (large:=large) (u:=u) (x:=x) Y H) root s t l D c<k:=by
    have hsz:(constructionSizeWithBase (Q:=Q) Y
      (actualMandatoryCount (large:=large) (u:=u) (x:=x) Y H) root s t l D c:ℝ) =
      ((supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p).card:ℝ)+
      (Fintype.card (ConstructionControl large root s t l D c
        (constructionWstar (actualMandatoryCount (large:=large) (u:=u) (x:=x) Y H))):ℝ)+
        primePowerCost (basePeriod Y):=by
      unfold constructionSizeWithBase ConstructionRow
      rw [Fintype.card_sum,←hMandCard]
      simp only [Nat.cast_add]
    exact_mod_cast hsz.trans_lt (hSmall.trans_le hkLo)
  have hEnd:k≤constructionSizeWithBase (Q:=Q) Y
      (actualFullCount (large:=large) (u:=u) (x:=x) Y H) root s t l D c:=by
    have hle:k≤(supplyFullModuli (large:=large) (u:=u) (x:=x) Y H p).card:=by
      exact_mod_cast hkHi.trans hLarge
    unfold constructionSizeWithBase ConstructionRow
    rw [Fintype.card_sum,←hFullCard]
    omega
  obtain ⟨U,hUI,hUX,hUC,hMandatory⟩:=main_physical_from_supply
    Y H X V J reserved C hY hC hSC hReserved hBound hSq hH hHX hV hRequired p hp hpC
    root s t l D c hRoot hCode hRootSwitch hCodePrime hSwitchPrime hu hBin
    hRootProd hCodeProd hRootSwitchProd hCodePrimeProd hSwitchPrimeProd
    k B hB hFull hTuple hStart hEnd hI hAdjust
  have hWeight:=physical_weight_of_mandatory (large:=large) (u:=u) (x:=x) Y H p U hMandatory
  rw [reciprocalMass_eq_weight] at hMass
  exact ⟨U,hUI,hUC,hUX,hMass.trans (by exact_mod_cast hWeight)⟩

end Erdos1189
