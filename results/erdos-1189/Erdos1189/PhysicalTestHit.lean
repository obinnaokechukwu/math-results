module
public import Erdos1189.TestCandidateRoster
public import Erdos1189.ActualEarlierChoice
public import Erdos1189.TestCandidateHitMass
import Mathlib.Tactic.Tauto

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Actual pointwise forcing in a test on any common good small draw:
some restricted prime exists in the last large bin, and every actual
surviving symbol there must trigger a retained candidate hit (after
dropping earlier large requirements). Earlier labels are avoided using
the genuine earlierAllowed sets, and if the remaining fully fixed
patterns all miss then the exact physical active free lemma gives an
escape. This is the pointwise substance behind (hit). -/
theorem physical_test_hit_required {I:Type*} [Fintype I] [DecidableEq I]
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
    (dummy:∀ j,Q j)
    (hcover:RowCovers constructionRowSupport R a) :
    (∃ q:Q (large i),(⟨large i,q⟩:ConstructionPrime I Q)∈activeFixedPrimes p R a code i) ∧
    ∀ (q:Q (large i)) (_hq:(⟨large i,q⟩:ConstructionPrime I Q)∈activeFixedPrimes p R a code i)
      (digit:Fin (p (large i) q)),
      digit∈availableAfterActive p R a code i y ⟨large i,q⟩ →
      ∃ r:TestCandidate (Q:=Q) w i,
        let row:=testCandidateRow (chosenRestrictedPrime p R a code) dummy r
        row∈retainedPatterns R ∧
          (∀ q∈patternSmallPrimeSet row,small q=a (.inl row) (.prime q.1 q.2)) ∧
          digit=a (.inl row) (.prime (large i) q) := by
  let F:=activeFixedPrimes p R a code i
  let U:=smallCompatiblePatterns p R a small
  have hAvail (q:ConstructionPrime I Q) (hq:q∈F):
      (earlierAllowed p R a code i y q).Nonempty :=
    earlierAllowed_nonempty p R a code i y (fun _=>rfl) hW hd q hq
  let word0 : ∀ q:ConstructionPrime I Q,Fin (p q.1 q.2):=fun q=>
    if hq:q∈F then (hAvail q hq).choose else ⟨0,hp q⟩
  have hw0 (q:ConstructionPrime I Q) (hq:q∈F):
      word0 q∈earlierAllowed p R a code i y q := by
    unfold word0
    rw [dite_eq_left hq]
    exact (hAvail q hq).choose_spec
  have hex (word:∀ q:ConstructionPrime I Q,Fin (p q.1 q.2))
      (hw:∀ q∈F,word q∈earlierAllowed p R a code i y q) :
      ∃ r∈U,patternLargePrimeSet r⊆F ∧ constructionLast r.1=i ∧
        ∀ q∈patternLargePrimeSet r,word q=a (.inl r) (.prime q.1 q.2) := by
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
  have hlast:∃ q:Q (large i),(⟨large i,q⟩:ConstructionPrime I Q)∈F := by
    obtain ⟨r,hr,hfix,he,hh⟩:=hex word0 hw0
    let j:↥r.1.val:=⟨large i,he ▸ constructionLast_mem r.1⟩
    let q:Q (large i):=r.2.1 j
    refine ⟨q,hfix ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,Finset.mem_attach _ _,rfl⟩,⟨i,rfl⟩⟩
  refine ⟨hlast,?_⟩
  intro q hq digit hdigit
  let last:ConstructionPrime I Q:=⟨large i,q⟩
  let word:=Function.update word0 last digit
  have hword (q':ConstructionPrime I Q) (hq':q'∈F):word q'∈earlierAllowed p R a code i y q' := by
    by_cases he:q'=last
    · subst q'
      rw [show word last=digit from Function.update_self last digit word0,earlierAllowed_last]
      exact hdigit
    · rw [show word q'=word0 q' from Function.update_of_ne he digit word0]
      exact hw0 q' hq'
  obtain ⟨r,hr,hfix,he,hh⟩:=hex word hword
  have hlarge (j:↥r.1.val) (hn:j.val∉smallTypeBins r.1):
      chosenRestrictedPrime p R a code j.val=some (r.2.1 j) := by
    have hL:constructionLargePrime large (⟨j.val,r.2.1 j⟩:ConstructionPrime I Q) := by
      by_contra h
      apply hn
      exact Finset.mem_filter.mpr ⟨j.property,fun k hk=>h ⟨k,hk⟩⟩
    have hqL:(⟨j.val,r.2.1 j⟩:ConstructionPrime I Q)∈patternLargePrimeSet r:=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,Finset.mem_attach _ _,rfl⟩,hL⟩
    exact (chosenRestrictedPrime_iff p R a code j.val (hunique j.val) _).mpr
      (Finset.mem_filter.mp (hfix hqL)).2.2
  obtain ⟨cand,hcand⟩:=testCandidateRow_complete i (chosenRestrictedPrime p R a code) dummy r he hlarge
  refine ⟨cand,?_⟩
  rw [hcand]
  obtain ⟨hrT,hrSmall⟩:=(mem_compatibleRows _ _ _ _ _ _).mp hr
  refine ⟨hrT,?_,?_⟩
  · intro q' hq'
    have he':=Finset.mem_filter.mp hq'
    exact hrSmall q' (Finset.mem_inter.mpr ⟨he'.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he'.2⟩⟩)
  · let j:↥r.1.val:=⟨large i,he ▸ constructionLast_mem r.1⟩
    let q':Q (large i):=r.2.1 j
    have hq'L:(⟨large i,q'⟩:ConstructionPrime I Q)∈patternLargePrimeSet r:=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,Finset.mem_attach _ _,rfl⟩,⟨i,rfl⟩⟩
    have hqq':q=q':=hunique (large i) q q' (Finset.mem_filter.mp hq).2.2
      (Finset.mem_filter.mp (hfix hq'L)).2.2
    have hlastL:last∈patternLargePrimeSet r:=by simpa [last,hqq'] using hq'L
    have him:=hh last hlastL
    exact (Function.update_self last digit word0).symm.trans him

end Erdos1189
