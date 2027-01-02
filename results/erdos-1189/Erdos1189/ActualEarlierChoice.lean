module
public import Erdos1189.PhysicalActiveFree
public import Erdos1189.EarlierLabelGreedy
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

section Earlier
variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I → Type*}
variable [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
variable {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
variable {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
variable {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
local notation "Row" => ConstructionRow w root s t l D c W
local notation "Pat" => ConstructionPattern Q w
local notation "Prime" => ConstructionPrime I Q

/-- Actual unique restricted prime of the chosen codeword, or none.
The rule does not use any pattern prescription. -/
noncomputable def chosenRestrictedPrime (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (code:∀ i,ActualBinCodeword p R a i) (i:I) : Option (Q i) :=
  if he:∃ q:Q i,4*h*(actualCodeSurvivors p R a i q (code i)).card<p i q
  then some (Classical.choose he) else none

omit [Fintype I] [∀ a,DecidableEq (Q a)] in
theorem chosenRestrictedPrime_iff (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (code:∀ i,ActualBinCodeword p R a i) (i:I)
    (hunique:∀ q q',4*h*(actualCodeSurvivors p R a i q (code i)).card<p i q →
      4*h*(actualCodeSurvivors p R a i q' (code i)).card<p i q' → q=q') (q:Q i) :
    chosenRestrictedPrime p R a code i=some q↔
      4*h*(actualCodeSurvivors p R a i q (code i)).card<p i q := by
  unfold chosenRestrictedPrime
  split
  · rename_i he
    constructor
    · intro hq
      have hq':=Option.some.inj hq
      exact hq' ▸ Classical.choose_spec he
    · intro hq
      exact congrArg some (hunique _ q (Classical.choose_spec he) hq)
  · rename_i hn
    constructor
    · simp
    · intro hq
      exact False.elim (hn ⟨q,hq⟩)

/-- Earlier labels potentially compatible with the one actual choice
per bin. We may over-avoid all such labels at their last prime, rather
than only those whose earlier large digits already agree. This costs
no additional symbols beyond the manuscript's W_j bound. -/
noncomputable def earlierRowsAtPrime (T:Finset Pat)
    (choice:∀ i,Option (Q i)) (i:Fin b) (q:Prime) : Finset Pat :=
  T.filter (fun r=>constructionLast r.1< i ∧ large (constructionLast r.1)=q.1 ∧
    ∀ j:↥r.1.val,choice j.val=some (r.2.1 j))

omit [Fintype I] [∀ a,Fintype (Q a)] in
theorem earlierRowsAtPrime_exact (T:Finset Pat) (choice:∀ i,Option (Q i))
    (i j:Fin b) (q:Q (large j)) (hj:j< i) :
    earlierRowsAtPrime T choice i ⟨large j,q⟩=compatibleLabelRows T choice j := by
  ext r
  simp only [earlierRowsAtPrime,compatibleLabelRows,Finset.mem_filter]
  constructor
  · rintro ⟨hr,hlt,he,hchoice⟩
    exact ⟨hr,large.injective he,hchoice⟩
  · rintro ⟨hr,he,hchoice⟩
    exact ⟨hr,he.symm ▸ hj,congrArg large he,hchoice⟩

omit [Fintype I] [∀ a,Fintype (Q a)] in
theorem earlierRowsAtPrime_last (T:Finset Pat) (choice:∀ i,Option (Q i))
    (i:Fin b) (q:Q (large i)) :
    earlierRowsAtPrime T choice i ⟨large i,q⟩=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  obtain ⟨_,hlt,he,_⟩:=Finset.mem_filter.mp hr
  have h:=large.injective he
  exact (lt_irrefl i) (h ▸ hlt)

/-- Physical earlier allowed alphabet, excluding every potentially
compatible earlier label's actual assigned last-prime symbol. -/
noncomputable def earlierAllowed (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (code:∀ i,ActualBinCodeword p R a i) (i:Fin b) (y:Fin (t i)) (q:Prime) :
    Finset (Fin (p q.1 q.2)) :=
  availableAfterActive p R a code i y q\
    (earlierRowsAtPrime (retainedPatterns R) (chosenRestrictedPrime p R a code) i q).image
      (fun r=>a (.inl r) (.prime q.1 q.2))

theorem earlierAllowed_card (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (code:∀ j,ActualBinCodeword p R a j) (i:Fin b) (y:Fin (t i))
    (j:Fin b) (q:Q (large j)) (hj:j< i) (k:ℕ)
    (hA:constructionWstar w j+k≤(availableAfterActive p R a code i y ⟨large j,q⟩).card) :
    k≤(earlierAllowed p R a code i y ⟨large j,q⟩).card := by
  unfold earlierAllowed
  rw [earlierRowsAtPrime_exact _ _ i j q hj]
  exact earlier_label_available _ _ _ _ _ k hA

theorem earlierAllowed_last (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (code:∀ j,ActualBinCodeword p R a j) (i:Fin b) (y:Fin (t i)) (q:Q (large i)) :
    earlierAllowed p R a code i y ⟨large i,q⟩=availableAfterActive p R a code i y ⟨large i,q⟩ := by
  simp only [earlierAllowed,earlierRowsAtPrime_last]
  change availableAfterActive p R a code i y ⟨large i,q⟩ \ (∅:Finset (Fin (p (large i) q))) = _
  exact Finset.sdiff_empty

/-- Every genuinely fixed large coordinate has a nonempty earlier
allowed alphabet: earlier bins retain the spare symbol, and the
last test bin is left wholly unchanged. -/
theorem earlierAllowed_nonempty (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (code:∀ j,ActualBinCodeword p R a j) (i:Fin b) (y:Fin (t i))
    (hW:∀ j,W j=constructionWstar w j)
    (hWpos:∀ j,0<W j ∧ W j+1≤D)
    (hd:∀ q∈allLargePrimes large,D≤(actualCodeSurvivors p R a q.1 q.2 (code q.1)).card)
    (q:Prime) (hq:q∈activeFixedPrimes p R a code i) :
    (earlierAllowed p R a code i y q).Nonempty := by
  obtain ⟨hqL,⟨⟨j,hj⟩,_⟩⟩:=Finset.mem_filter.mp hq
  obtain ⟨a',r⟩:=q
  change large j.val=a' at hj
  subst a'
  have hsp:W j.val+(if j.val< i then 1 else 0)≤
      (availableAfterActive p R a code i y ⟨large j.val,r⟩).card := by
    rw [availableAfterActive_tested]
    exact activePrimeAlphabet_spare p R a i j r (code (large j.val)) y (hd _ hqL) (hWpos j.val).2
  apply Finset.card_pos.mp
  by_cases hlt:j.val< i
  · simp only [hlt,ite_true,hW] at hsp
    exact earlierAllowed_card p R a code i y j.val r hlt 1 hsp
  · have he:j.val=i:=le_antisymm j.property (le_of_not_gt hlt)
    have he':j=⟨i,le_rfl⟩:=Subtype.ext he
    subst j
    rw [earlierAllowed_last]
    simp only [lt_irrefl,ite_false,Nat.add_zero] at hsp
    exact (hWpos i).1.trans_le hsp

/-- Every small-compatible pattern from an earlier test whose whole
large part is fixed is avoided by selecting each fixed prime from
its actual earlierAllowed alphabet. The induction's sole-reservation
premise entails the displayed small-prime choice implication. -/
theorem earlierAllowed_avoids_prior (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (code:∀ j,ActualBinCodeword p R a j) (i:Fin b) (y:Fin (t i))
    (small:∀ q:Prime,Fin (p q.1 q.2))
    (fixedWord:∀ q:Prime,Fin (p q.1 q.2))
    (hchosen:∀ q∈activeFixedPrimes p R a code i,
      fixedWord q∈earlierAllowed p R a code i y q)
    (hunique:∀ j q q',4*h*(actualCodeSurvivors p R a j q (code j)).card<p j q →
      4*h*(actualCodeSurvivors p R a j q' (code j)).card<p j q' → q=q')
    (hprior:∀ r∈retainedPatterns R,constructionLast r.1< i →
      ∀ q∈patternSmallPrimeSet r,small q=a (.inl r) (.prime q.1 q.2) →
        chosenRestrictedPrime p R a code q.1=some q.2)
    (r:Pat) (hr:r∈smallCompatiblePatterns p R a small)
    (hlt:constructionLast r.1< i) (hfix:patternLargePrimeSet r⊆activeFixedPrimes p R a code i) :
    ¬∀ q∈patternLargePrimeSet r,fixedWord q=a (.inl r) (.prime q.1 q.2) := by
  intro hhit
  obtain ⟨hrT,hrSmall⟩:=(mem_compatibleRows _ _ _ _ _ _).mp hr
  have htuple:∀ j:↥r.1.val,chosenRestrictedPrime p R a code j.val=some (r.2.1 j) := by
    intro j
    let q:Prime:=⟨j.val,r.2.1 j⟩
    have hq:q∈patternPrimeSet r:=Finset.mem_image.mpr ⟨j,Finset.mem_attach _ _,rfl⟩
    by_cases hlarge:constructionLargePrime large q
    · have hqL:q∈patternLargePrimeSet r:=Finset.mem_filter.mpr ⟨hq,hlarge⟩
      exact (chosenRestrictedPrime_iff p R a code j.val (hunique j.val) _).mpr
        (Finset.mem_filter.mp (hfix hqL)).2.2
    · have hqS:q∈patternSmallPrimeSet r:=Finset.mem_filter.mpr ⟨hq,hlarge⟩
      apply hprior r hrT hlt q hqS
      exact hrSmall q (Finset.mem_inter.mpr ⟨hq,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlarge⟩⟩)
  let j:↥r.1.val:=⟨large (constructionLast r.1),constructionLast_mem r.1⟩
  let q:Prime:=⟨j.val,r.2.1 j⟩
  have hq:q∈patternLargePrimeSet r:=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,Finset.mem_attach _ _,rfl⟩,
      ⟨constructionLast r.1,rfl⟩⟩
  have hrE:r∈earlierRowsAtPrime (retainedPatterns R) (chosenRestrictedPrime p R a code) i q :=
    Finset.mem_filter.mpr ⟨hrT,hlt,rfl,htuple⟩
  exact (Finset.mem_sdiff.mp (hchosen q (hfix hq))).2
    (Finset.mem_image.mpr ⟨r,hrE,(hhit q hq).symm⟩)

end Earlier
end Erdos1189
