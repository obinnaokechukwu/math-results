module
public import Erdos1189.PhysicalTestHit

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Actual fully fixed hit under any genuine earlierAllowed choices.
This is the precise shared full-hit witness used for both original
slot forcing and the later independent earlier-symbol deficit. -/
theorem physical_test_full_hit {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ}
    (p:∀ a,Q a → ℕ)
    (R:Finset (ConstructionRow w root s t l D c (constructionWstar w)))
    (a:ConstructionRow w root s t l D c (constructionWstar w) → Word (constructionAlphabet root s t p))
    (z:Fin root) (hz:z∈actualRootSurvivors p R a)
    (i:Fin b) (y:Fin (t i)) (hy:y∈actualSwitchSurvivors p R a i z)
    (hinactive:∀ j≠i,t j≤2*(actualSwitchSurvivors p R a j z).card)
    (hcost:∀ i',2*(∑ j:{j:Fin b // j≤ i'},(∑ _q:Q (large j.val),
      (D-constructionWstar w j.val-(if j.val< i' then 1 else 0))))<t i')
    (code:∀ j,ActualBinCodeword p R a j)
    (small:∀ q:ConstructionPrime I Q,Fin (p q.1 q.2))
    (hsmall:∀ q∈allSmallPrimes large,small q∈actualCodeSurvivors p R a q.1 q.2 (code q.1))
    (hprior:∀ r∈retainedPatterns R,constructionLast r.1< i →
      ∀ q∈patternSmallPrimeSet r,small q=a (.inl r) (.prime q.1 q.2) →
        chosenRestrictedPrime p R a code q.1=some q.2)
    (hcard:∀ r∈retainedPatterns R,r.1.val.card≤h)
    (N:ℕ) (hgood:∀ J:Finset (ConstructionPrime I Q),
      ((smallCompatiblePatterns p R a small).filter (fun r=>patternLargePrimeSet r=J)).card≤N)
    (hD:0<D) (hW:∀ j,0<constructionWstar w j ∧ constructionWstar w j+1≤D)
    (hp:∀ q:ConstructionPrime I Q,0<p q.1 q.2)
    (hP:∀ q∈allLargePrimes large,8*h*D≤p q.1 q.2)
    (hd:∀ q∈allLargePrimes large,D≤(actualCodeSurvivors p R a q.1 q.2 (code q.1)).card)
    (hunique:∀ j q q',4*h*(actualCodeSurvivors p R a j q (code j)).card<p j q →
      4*h*(actualCodeSurvivors p R a j q' (code j)).card<p j q' → q=q')
    (C:ℝ) (hC:2/(D:ℝ)≤C)
    (hCP:∀ q∈allLargePrimes large,16*(h:ℝ)/(p q.1 q.2:ℝ)≤C)
    (hRate:(((b+1)^h*N:ℕ):ℝ)*C*Real.exp
      (2*(b:ℝ)/(D:ℝ)+16*(h:ℝ)*(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ)))≤1)
    (hcover:RowCovers constructionRowSupport R a)
    (word:∀ q:ConstructionPrime I Q,Fin (p q.1 q.2))
    (hw:∀ q∈activeFixedPrimes p R a code i,word q∈earlierAllowed p R a code i y q) :
    ∃ r∈smallCompatiblePatterns p R a small,
      patternLargePrimeSet r⊆activeFixedPrimes p R a code i ∧ constructionLast r.1=i ∧
      ∀ q∈patternLargePrimeSet r,word q=a (.inl r) (.prime q.1 q.2) := by
  let F:=activeFixedPrimes p R a code i
  let U:=smallCompatiblePatterns p R a small
  have hchosen (q:ConstructionPrime I Q) (hq:q∈F):
      word q∈availableAfterActive p R a code i y q:=(Finset.mem_sdiff.mp (hw q hq)).1
  have hHit:∃ r∈U,patternLargePrimeSet r⊆F ∧
      ∀ q∈patternLargePrimeSet r,word q=a (.inl r) (.prime q.1 q.2) := by
    by_contra hn
    have hNoFull:∀ r∈U,patternLargePrimeSet r⊆F →
        ¬∀ q∈patternLargePrimeSet r,word q=a (.inl r) (.prime q.1 q.2) :=
      fun r hr hfix hh=>hn ⟨r,hr,hfix,hh⟩
    exact (physical_active_free p R a z hz i y hy hinactive hcost code small hsmall word
      hchosen hNoFull hcard N hgood hD hW hp hP hd hunique C hC hCP hRate) hcover
  obtain ⟨r,hr,hfix,hh⟩:=hHit
  have hnprev:¬constructionLast r.1< i:=by
    intro hlt
    exact (earlierAllowed_avoids_prior p R a code i y small word hw hunique hprior r hr hlt hfix) hh
  let j:↥r.1.val:=⟨large (constructionLast r.1),constructionLast_mem r.1⟩
  let q:ConstructionPrime I Q:=⟨j.val,r.2.1 j⟩
  have hq:q∈patternLargePrimeSet r:=Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨j,Finset.mem_attach _ _,rfl⟩,⟨constructionLast r.1,rfl⟩⟩
  obtain ⟨k,hk⟩:=(Finset.mem_filter.mp (hfix hq)).2.1
  have he:k.val=constructionLast r.1:=large.injective hk
  have hle:constructionLast r.1≤ i:=he ▸ k.property
  exact ⟨r,hr,hfix,le_antisymm hle (le_of_not_gt hnprev),hh⟩

end Erdos1189
