module
public import Erdos1189.PhysicalTestFullHit

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Pointwise full-hit test when the earlier and final prime symbols
are both fixed to any actual allowed values. In addition to ordinary
candidate hit, the designated pair candidate must agree with the
independently selected earlier symbol. -/
theorem physical_test_extra_hit {I:Type*} [Fintype I] [DecidableEq I]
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
    (hcover:RowCovers constructionRowSupport R a)
    (j:Fin b) (hj:j< i) (qj:Q (large j)) (qi:Q (large i))
    (_hjFix:(⟨large j,qj⟩:ConstructionPrime I Q)∈activeFixedPrimes p R a code i)
    (hiFix:(⟨large i,qi⟩:ConstructionPrime I Q)∈activeFixedPrimes p R a code i)
    (dj:Fin (p (large j) qj)) (di:Fin (p (large i) qi))
    (hdj:dj∈earlierAllowed p R a code i y ⟨large j,qj⟩)
    (hdi:di∈availableAfterActive p R a code i y ⟨large i,qi⟩)
    (target:TestCandidate (Q:=Q) w i)
    (hTarget:(⟨large j,qj⟩:ConstructionPrime I Q)∈
      patternLargePrimeSet (testCandidateRow (chosenRestrictedPrime p R a code) dummy target)) :
    ∃ r:TestCandidate (Q:=Q) w i,
      let row:=testCandidateRow (chosenRestrictedPrime p R a code) dummy r
      row∈retainedPatterns R ∧
      (∀ q∈patternSmallPrimeSet row,small q=a (.inl row) (.prime q.1 q.2)) ∧
      di=a (.inl row) (.prime (large i) qi) ∧
      (r=target → dj=a (.inl row) (.prime (large j) qj)) := by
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
  let qJ:ConstructionPrime I Q:=⟨large j,qj⟩
  let qI:ConstructionPrime I Q:=⟨large i,qi⟩
  have hne:qJ≠qI:=fun he=>hj.ne (large.injective (congrArg Sigma.fst he))
  let wordJ:=Function.update word0 qJ dj
  let word:=Function.update wordJ qI di
  have hwordJ (q:ConstructionPrime I Q) (hq:q∈F):wordJ q∈earlierAllowed p R a code i y q := by
    by_cases he:q=qJ
    · subst q
      rw [show wordJ qJ=dj from Function.update_self qJ dj word0]
      exact hdj
    · rw [show wordJ q=word0 q from Function.update_of_ne he dj word0]
      exact hw0 q hq
  have hword (q:ConstructionPrime I Q) (hq:q∈F):word q∈earlierAllowed p R a code i y q := by
    by_cases he:q=qI
    · subst q
      rw [show word qI=di from Function.update_self qI di wordJ,earlierAllowed_last]
      exact hdi
    · rw [show word q=wordJ q from Function.update_of_ne he di wordJ]
      exact hwordJ q hq
  obtain ⟨r,hr,hfix,he,hh⟩:=physical_test_full_hit p R a z hz i y hy hinactive hcost code small hsmall
    hprior hcard N hgood hD hW hp hP hd hunique C hC hCP hRate hcover word hword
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
  refine ⟨hrT,?_,?_,?_⟩
  · intro q' hq'
    have he':=Finset.mem_filter.mp hq'
    exact hrSmall q' (Finset.mem_inter.mpr ⟨he'.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he'.2⟩⟩)
  · let k:↥r.1.val:=⟨large i,he ▸ constructionLast_mem r.1⟩
    let q':Q (large i):=r.2.1 k
    have hq'L:(⟨large i,q'⟩:ConstructionPrime I Q)∈patternLargePrimeSet r:=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k,Finset.mem_attach _ _,rfl⟩,⟨i,rfl⟩⟩
    have hqq':qi=q':=hunique (large i) qi q' (Finset.mem_filter.mp hiFix).2.2
      (Finset.mem_filter.mp (hfix hq'L)).2.2
    have hlastL:qI∈patternLargePrimeSet r:=by simpa [qI,hqq'] using hq'L
    exact (Function.update_self qI di wordJ).symm.trans (hh qI hlastL)
  · intro ht
    have hqL:qJ∈patternLargePrimeSet r:=by rw [←hcand,ht];exact hTarget
    have hEq:word qJ=dj:= (Function.update_of_ne hne di wordJ).trans (Function.update_self qJ dj word0)
    exact hEq.symm.trans (hh qJ hqL)

end Erdos1189
