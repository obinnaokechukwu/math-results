module
public import Erdos1189.ActualControlEscape
public import Erdos1189.PartialEscape
public import Erdos1189.ConstructionRates
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

section Inactive
variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I → Type*}
variable [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
variable {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
variable {w:ConstructionType large u x → ℕ} {root:ℕ}
variable {s:I → Fin h → ℕ} {t:Fin b → ℕ} {l:I → ℕ}
variable {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
local notation "Row" => ConstructionRow w root s t l D c W
local notation "Pat" => ConstructionPattern Q w
local notation "Prime" => ConstructionPrime I Q
local notation "BlockSP" => switchPrimeBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)

noncomputable def retainedPatterns (R:Finset Row) : Finset Pat :=
  Finset.univ.filter (fun r=>Sum.inl r∈R)

noncomputable def allSmallPrimes (large:Fin b ↪ I) : Finset Prime :=
  Finset.univ.filter (fun q=>¬constructionLargePrime large q)

noncomputable def allLargePrimes (large:Fin b ↪ I) : Finset Prime :=
  Finset.univ.filter (constructionLargePrime large)

theorem pattern_erase_small_eq (r:Pat) :
    patternPrimeSet r\allSmallPrimes large=patternLargePrimeSet r := by
  ext q
  simp [allSmallPrimes,patternLargePrimeSet]

omit [Fintype I] [∀ a,Fintype (Q a)] in
theorem pattern_has_large_prime (r:Pat) : (patternLargePrimeSet r).Nonempty := by
  let i:↥r.1.val:=⟨large (constructionLast r.1),constructionLast_mem r.1⟩
  refine ⟨⟨i.val,r.2.1 i⟩,Finset.mem_filter.mpr ⟨?_,?_⟩⟩
  · exact Finset.mem_image.mpr ⟨i,Finset.mem_attach _ _,rfl⟩
  · exact ⟨constructionLast r.1,rfl⟩

/-- The actual compatible labelled patterns after a fixed small draw.
These are exactly the rows counted by N_J in the manuscript. -/
noncomputable def smallCompatiblePatterns (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (z:∀ q:Prime,Fin (p q.1 q.2)) : Finset Pat :=
  compatibleRows (retainedPatterns R) patternPrimeSet
    (fun r q=>a (.inl r) (.prime q.1 q.2)) (allSmallPrimes large) z

/-- If the common good small draw has N_J≤N and the numeric local
free-weight estimate holds, an inactive root value gives a genuine
escape: no large coordinate is fixed; all large primes have their real
code-surviving alphabets; the physical inactive switches are completed
last. This is exactly the first forcing step after Lemma free. -/
theorem inactive_root_escape (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (z:Fin root) (hz:z∈actualRootSurvivors p R a)
    (code:∀ i,ActualBinCodeword p R a i)
    (small:∀ q:Prime,Fin (p q.1 q.2))
    (hsmall:∀ q∈allSmallPrimes large,small q∈actualCodeSurvivors p R a q.1 q.2 (code q.1))
    (hcode:∀ i q,0<(actualCodeSurvivors p R a i q (code i)).card)
    (hinactive:∀ i,t i≤2*(actualSwitchSurvivors p R a i z).card)
    (hcost:∀ i,2*(∑ j:{j:Fin b // j≤ i},(∑ _q:Q (large j.val),
      (D-W j.val-(if j.val< i then 1 else 0))))<t i)
    (N:ℕ)
    (hgood:∀ J:Finset Prime,
      ((smallCompatiblePatterns p R a small).filter (fun r=>patternLargePrimeSet r=J)).card≤N)
    (hweight:∀ q∈allLargePrimes large,
      (N:ℝ)*(2/((actualCodeSurvivors p R a q.1 q.2 (code q.1)).card:ℝ))*
        ∏ j∈(allLargePrimes large).erase q,
          (1+2/((actualCodeSurvivors p R a j.1 j.2 (code j.1)).card:ℝ))≤1) :
    ¬RowCovers constructionRowSupport R a := by
  let S:∀ q:Prime,Finset (Fin (p q.1 q.2)):=fun q=>
    if q∈allSmallPrimes large then {small q} else actualCodeSurvivors p R a q.1 q.2 (code q.1)
  let T:=retainedPatterns R
  let U:=smallCompatiblePatterns p R a small
  let v:Pat → ∀ q:Prime,Fin (p q.1 q.2):=fun r q=>a (.inl r) (.prime q.1 q.2)
  let B:Finset Prime:=allSmallPrimes large
  let F:Finset Prime:=allLargePrimes large
  have hSF (q:Prime) (hq:q∈F):S q=actualCodeSurvivors p R a q.1 q.2 (code q.1) := by
    have hn:q∉B:=by simpa [B,F,allSmallPrimes,allLargePrimes] using (Finset.mem_filter.mp hq).2
    exact ite_eq_right hn
  have hs (q:Prime):(S q).Nonempty := by
    unfold S
    split
    · simp
    · exact Finset.card_pos.mp (hcode q.1 q.2)
  have hf (q:Prime) (hq:q∈B):S q={small q}:=ite_eq_left hq
  have hNoFull:∀ r∈T,patternPrimeSet r⊆B → ¬∀ q∈patternPrimeSet r,small q=v r q := by
    intro r _ hsub _
    obtain ⟨q,hq⟩:=pattern_has_large_prime r
    have hq':=Finset.mem_filter.mp hq
    have hsmall':q∈B:=hsub hq'.1
    exact (Finset.mem_filter.mp hsmall').2 hq'.2
  have hsub (r:Pat):patternLargePrimeSet r⊆F := by
    intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hq).2⟩
  have hav:∀ q∉B,
      (∑ r∈U.filter (fun r=>q∈patternPrimeSet r\B),
        ∏ j∈patternPrimeSet r\B,2/((S j).card:ℝ))≤1 := by
    intro q hq
    have hqF:q∈F:=by simpa [B,F,allSmallPrimes,allLargePrimes] using hq
    let A:=U.filter (fun r=>q∈patternPrimeSet r\B)
    let ω:Prime → ℝ:=fun j=>2/((S j).card:ℝ)
    have hω:∀ j,0≤ω j:=by intro j;unfold ω;positivity
    have hh:=free_support_weight_bound F q A (fun r=>patternPrimeSet r\B) ω hω
      (N:ℝ) (by positivity)
    have hE:∀ r∈A,patternPrimeSet r\B⊆F ∧ q∈patternPrimeSet r\B := by
      intro r hr
      exact ⟨by rw [pattern_erase_small_eq];exact hsub r,(Finset.mem_filter.mp hr).2⟩
    have hM:∀ K⊆F,q∈K → ((A.filter fun r=>patternPrimeSet r\B=K).card:ℝ)≤(N:ℝ) := by
      intro K _ _
      have hsub':A.filter (fun r=>patternPrimeSet r\B=K)⊆
          U.filter (fun r=>patternLargePrimeSet r=K) := by
        intro r hr
        obtain ⟨ha,he⟩:=Finset.mem_filter.mp hr
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,by rw [←pattern_erase_small_eq];exact he⟩
      exact_mod_cast (Finset.card_le_card hsub').trans (hgood K)
    refine (hh hE hM).trans ?_
    have hqS:=hSF q hqF
    unfold ω
    rw [hqS]
    have hpS:(∏ j∈F.erase q,(1+2/((S j).card:ℝ)))=
        ∏ j∈F.erase q,(1+2/((actualCodeSurvivors p R a j.1 j.2 (code j.1)).card:ℝ)) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [hSF j (Finset.mem_of_mem_erase hj)]
    rw [hpS]
    exact hweight q hqF
  obtain ⟨prime,hprime,hfix,havoid⟩:=partial_escape_extend S hs T patternPrimeSet v B small hf hNoFull hav
  have hpc (i:I) (q:Q i):prime ⟨i,q⟩∈actualCodeSurvivors p R a i q (code i) := by
    by_cases hq:(⟨i,q⟩:Prime)∈B
    · rw [hfix _ hq]
      exact hsmall _ hq
    · have hh:=hprime ⟨i,q⟩
      change (⟨i,q⟩:Prime)∉allSmallPrimes large at hq
      simpa only [S,ite_eq_right hq] using hh
  have hswi (i:Fin b):∃ y∈actualSwitchSurvivors p R a i z,
      ∀ r∈R∩allSwitchPrimeRows i,y≠a r (.switch i) :=
    inactiveSwitch_choice p R a i z (hinactive i) (hcost i)
  choose sw hsw hswAvoid using hswi
  apply actual_control_escape p R a z hz code (fun i q=>prime ⟨i,q⟩) hpc sw hsw
  · intro i j q r hr
    left
    apply hswAvoid i r
    refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hr).1,?_⟩
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨q,Finset.mem_univ _,(Finset.mem_inter.mp hr).2⟩⟩
  · intro r hr
    have hrT:r∈T:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩
    by_contra hn
    apply havoid r hrT
    intro q hq
    by_contra hh
    exact hn ⟨q,hq,hh⟩

end Inactive
end Erdos1189
