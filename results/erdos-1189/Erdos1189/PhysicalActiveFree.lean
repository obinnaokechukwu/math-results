module
public import Erdos1189.ActiveFreeWeight
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Complete finite physical Lemma free for an active test. The fixed
prime roster, surviving alphabets, restoration count and local
weighted bound are all derived from the same actual code choices and
retained row identities. Only the manuscript numerical rate and good
small-draw event remain as premises. -/
theorem physical_active_free {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
    (p:∀ a,Q a → ℕ) (R:Finset (ConstructionRow w root s t l D c W))
    (a:ConstructionRow w root s t l D c W → Word (constructionAlphabet root s t p))
    (z:Fin root) (hz:z∈actualRootSurvivors p R a)
    (i:Fin b) (y:Fin (t i)) (hy:y∈actualSwitchSurvivors p R a i z)
    (hinactive:∀ j≠i,t j≤2*(actualSwitchSurvivors p R a j z).card)
    (hcost:∀ i',2*(∑ j:{j:Fin b // j≤ i'},(∑ _q:Q (large j.val),
      (D-W j.val-(if j.val< i' then 1 else 0))))<t i')
    (code:∀ j,ActualBinCodeword p R a j)
    (small:∀ q:ConstructionPrime I Q,Fin (p q.1 q.2))
    (hsmall:∀ q∈allSmallPrimes large,small q∈actualCodeSurvivors p R a q.1 q.2 (code q.1))
    (fixedWord:∀ q:ConstructionPrime I Q,Fin (p q.1 q.2))
    (hchosen:∀ q∈activeFixedPrimes p R a code i,
      fixedWord q∈availableAfterActive p R a code i y q)
    (hNoFull:∀ r∈smallCompatiblePatterns p R a small,
      patternLargePrimeSet r⊆activeFixedPrimes p R a code i →
      ¬∀ q∈patternLargePrimeSet r,fixedWord q=a (.inl r) (.prime q.1 q.2))
    (hcard:∀ r∈retainedPatterns R,r.1.val.card≤h)
    (N:ℕ) (hgood:∀ J:Finset (ConstructionPrime I Q),
      ((smallCompatiblePatterns p R a small).filter (fun r=>patternLargePrimeSet r=J)).card≤N)
    (hD:0<D) (hW:∀ j,0<W j ∧ W j+1≤D)
    (hp:∀ q:ConstructionPrime I Q,0<p q.1 q.2)
    (hP:∀ q∈allLargePrimes large,8*h*D≤p q.1 q.2)
    (hd:∀ q∈allLargePrimes large,D≤(actualCodeSurvivors p R a q.1 q.2 (code q.1)).card)
    (hunique:∀ j q q',4*h*(actualCodeSurvivors p R a j q (code j)).card<p j q →
      4*h*(actualCodeSurvivors p R a j q' (code j)).card<p j q' → q=q')
    (C:ℝ) (hC:2/(D:ℝ)≤C)
    (hCP:∀ q∈allLargePrimes large,16*(h:ℝ)/(p q.1 q.2:ℝ)≤C)
    (hRate:(((b+1)^h*N:ℕ):ℝ)*C*Real.exp
      (2*(b:ℝ)/(D:ℝ)+16*(h:ℝ)*(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ)))≤1) :
    ¬RowCovers constructionRowSupport R a := by
  let fixed:=activeFixedPrimes p R a code i
  let F:=allLargePrimes large\fixed
  let ω:=fun q:ConstructionPrime I Q=>2/((availableAfterActive p R a code i y q).card:ℝ)
  have hfix:fixed⊆allLargePrimes large:=activeFixedPrimes_subset p R a code i
  have hfixcard:fixed.card≤b:=activeFixedPrimes_card p R a code i hunique
  obtain ⟨hω,hωsum⟩:=active_free_weight_bound p R a code i y hD hW hp hP hd hunique C hC hCP
  have hC0:0≤C:=(by positivity : 0≤2/(D:ℝ)).trans hC
  have hAvail:=active_large_available_nonempty p R a code i y hD hW hd
  apply active_root_free_escape p R a z hz i y hy hinactive hcost code small hsmall
    fixed hfix fixedWord hchosen hAvail hNoFull hcard N hgood
  intro q hq
  change (((fixed.card+1)^h*N:ℕ):ℝ)*ω q*∏ j∈F.erase q,(1+ω j)≤1
  let K:=2*(b:ℝ)/(D:ℝ)+16*(h:ℝ)*(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ))
  have hsum:(∑ j∈F.erase q,ω j)≤K :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun j _ _=>by unfold ω;positivity)).trans hωsum
  have hpw:=construction_free_product_bound (F.erase q) ω (fun j _=>by unfold ω;positivity) K hsum
  have hN:(((fixed.card+1)^h*N:ℕ):ℝ)≤(((b+1)^h*N:ℕ):ℝ):=by
    exact_mod_cast Nat.mul_le_mul_right N (Nat.pow_le_pow_left (Nat.succ_le_succ hfixcard) h)
  have h1:=mul_le_mul hN (hω q hq) (by positivity) (by positivity)
  exact (mul_le_mul h1 hpw (Finset.prod_nonneg (fun j _=>by unfold ω;positivity))
    (mul_nonneg (by positivity) hC0)).trans hRate

end Erdos1189
