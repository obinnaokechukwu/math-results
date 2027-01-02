module
public import Erdos1189.MainPhysicalTrace
public import Erdos1189.ActualPatternTrace

@[expose] public section
namespace Erdos1189
open scoped BigOperators

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
  {b h:ℕ} {large:Fin b↪I} {u:I→ℕ} {x:ℕ}

/-- Final actual arithmetic construction from the mandatory/full
pattern multiplier supplies and the uniform original control
proposition. There is no abstract multiplicity path premise: the
literal finite increment trace is constructed from the actual
available multiplier counts. The full switch bound implies all
intermediate switch bounds. -/
theorem main_physical_from_supply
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
    (k:ℕ) (B:ℝ) (hB:0≤B)
    (hFull:∀ j,constructionWstar (actualFullCount (large:=large) (u:=u) (x:=x) Y H) j+1≤D)
    (hTuple:∀ A:ConstructionType large u x,(Fintype.card (ConstructionTuple Q A):ℝ)≤B)
    (hStart:constructionSizeWithBase (Q:=Q) Y
      (actualMandatoryCount (large:=large) (u:=u) (x:=x) Y H) root s t l D c<k)
    (hEnd:k≤constructionSizeWithBase (Q:=Q) Y
      (actualFullCount (large:=large) (u:=u) (x:=x) Y H) root s t l D c)
    (hI:∀ w:ConstructionType large u x→ℕ,
      (∀ A,0<w A ∧ actualMandatoryCount Y H A≤w A ∧ w A≤actualFullCount Y H A) →
      (∀ j,constructionWstar w j+1≤D) →
      RowIrreducible p constructionRowSupport
        (Finset.univ:Finset (ConstructionRow w root s t l D c (constructionWstar w))))
    (hAdjust:∀ gap:ℕ,(gap:ℝ)≤B→
      ∃ extra≤J,∃ A O:Finset ℕ,A⊆oddPrimeExtras Y ∧ O⊆reserved ∧
        extra+(∑ p∈A,(p-1))+(∑ p∈O,(p-1))=gap) :
    ∃ U:Finset ℕ,Irreducible U ∧ (∀ m∈U,m≤x) ∧ U.card=k ∧
      ∀ (A:ConstructionType large u x) (f:ConstructionTuple Q A) d,
        d∈mandatoryPatternMultipliers Y H A→
        (∏ i∈constructionKeySupport (h:=h) (.pattern A f),p i)*d∈U := by
  obtain ⟨n,w,h0,hN,hbounds,hCap,hStep⟩:=actual_pattern_trace Y H D hH hu hFull
  exact main_physical_from_trace Y H X V J reserved C hY hC hSC hReserved hBound hSq hHX hV
    hRequired p hp hpC root s t l D c hRoot hCode hRootSwitch hCodePrime hSwitchPrime
    hu hBin hRootProd hCodeProd hRootSwitchProd hCodePrimeProd hSwitchPrimeProd w n k B hB
    hStep (fun i _=>hCap i) hTuple (by rw [h0];exact hStart) (by rw [hN];exact hEnd)
    (fun i _=>hI (w i) (hbounds i) (hCap i))
    (fun i _ A=>⟨(hbounds i A).2.1,(hbounds i A).2.2⟩) hAdjust

end Erdos1189
