module
public import Erdos1189.ActiveSwitchAvailable
public import Erdos1189.InactiveRootEscape
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

section Active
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

/-- The active-test case of the exact partial-escape lemma: preserve
the common good small draw and the genuinely fixed large coordinates,
extend on actual available alphabets after the active switch, then
choose all inactive switches last. If no fully fixed pattern hits,
the real original covering sublist cannot cover. -/
theorem active_root_free_escape (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (z:Fin root) (hz:z∈actualRootSurvivors p R a)
    (i:Fin b) (y:Fin (t i)) (hy:y∈actualSwitchSurvivors p R a i z)
    (hinactive:∀ j≠i,t j≤2*(actualSwitchSurvivors p R a j z).card)
    (hcost:∀ i',2*(∑ j:{j:Fin b // j≤ i'},(∑ _q:Q (large j.val),
      (D-W j.val-(if j.val< i' then 1 else 0))))<t i')
    (code:∀ j,ActualBinCodeword p R a j)
    (small:∀ q:Prime,Fin (p q.1 q.2))
    (hsmall:∀ q∈allSmallPrimes large,small q∈actualCodeSurvivors p R a q.1 q.2 (code q.1))
    (fixed:Finset Prime) (hfixed:fixed⊆allLargePrimes large)
    (fixedWord:∀ q:Prime,Fin (p q.1 q.2))
    (hchosen:∀ q∈fixed,fixedWord q∈availableAfterActive p R a code i y q)
    (hAvail:∀ q∈allLargePrimes large,(availableAfterActive p R a code i y q).Nonempty)
    (hNoFull:∀ r∈smallCompatiblePatterns p R a small,patternLargePrimeSet r⊆fixed →
      ¬∀ q∈patternLargePrimeSet r,fixedWord q=a (.inl r) (.prime q.1 q.2))
    (hcard:∀ r∈retainedPatterns R,r.1.val.card≤h)
    (N:ℕ) (hgood:∀ J:Finset Prime,
      ((smallCompatiblePatterns p R a small).filter (fun r=>patternLargePrimeSet r=J)).card≤N)
    (hweight:∀ q∈allLargePrimes large\fixed,
      (((fixed.card+1)^h*N:ℕ):ℝ)*(2/((availableAfterActive p R a code i y q).card:ℝ))*
        ∏ j∈(allLargePrimes large\fixed).erase q,
          (1+2/((availableAfterActive p R a code i y j).card:ℝ))≤1) :
    ¬RowCovers constructionRowSupport R a := by
  let Bsmall:Finset Prime:=allSmallPrimes large
  let F:Finset Prime:=allLargePrimes large\fixed
  let U:=smallCompatiblePatterns p R a small
  let E:Pat → Finset Prime:=patternLargePrimeSet
  let v:Pat → ∀ q:Prime,Fin (p q.1 q.2):=fun r q=>a (.inl r) (.prime q.1 q.2)
  let S:∀ q:Prime,Finset (Fin (p q.1 q.2)):=fun q=>
    if q∈Bsmall then {small q} else if q∈fixed then {fixedWord q} else availableAfterActive p R a code i y q
  have hSL (q:Prime):q∈allLargePrimes large↔q∉Bsmall := by
    simp [Bsmall,allLargePrimes,allSmallPrimes]
  have hSF (q:Prime) (hq:q∈F):S q=availableAfterActive p R a code i y q := by
    have hh:=Finset.mem_sdiff.mp hq
    simp [S,(hSL q).mp hh.1,hh.2]
  have hs (q:Prime):(S q).Nonempty := by
    unfold S
    split
    · simp
    · rename_i hn
      split
      · simp
      · exact hAvail q ((hSL q).mpr hn)
  have hfix (q:Prime) (hq:q∈fixed):S q={fixedWord q}:=by
    simp [S,(hSL q).mp (hfixed hq),hq]
  have hsub (r:Pat):E r⊆allLargePrimes large:=by
    intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hq).2⟩
  have hUcard (r:Pat) (hr:r∈U):(E r).card≤h := by
    have hrT:r∈retainedPatterns R:=(mem_compatibleRows _ _ _ _ _ _).mp hr |>.1
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
      ((patternPrimeSet_card r).trans_le (hcard r hrT))
  let T':Finset Pat:=compatibleRows U E v fixed fixedWord
  have hTsub:T'⊆U:=fun r hr=>((mem_compatibleRows _ _ _ _ _ _).mp hr).1
  have hTN (J:Finset Prime):(T'.filter (fun r=>E r=J)).card≤N := by
    apply le_trans (Finset.card_le_card (t:=U.filter (fun r=>E r=J)) ?_) (hgood J)
    intro r hr
    exact Finset.mem_filter.mpr ⟨hTsub (Finset.mem_filter.mp hr).1,(Finset.mem_filter.mp hr).2⟩
  have hav:∀ q∉fixed,
      (∑ r∈T'.filter (fun r=>q∈E r\fixed),∏ j∈E r\fixed,2/((S j).card:ℝ))≤1 := by
    intro q hq
    by_cases hqF:q∈F
    · let ω:Prime → ℝ:=fun j=>2/((S j).card:ℝ)
      have hw:∀ j,0≤ω j:=by intro j;unfold ω;positivity
      have hb:=partial_escape_weight_bound T' E fixed F q ω hw h N
        (fun r hr=>by
          intro j hj
          have he:=Finset.mem_sdiff.mp hj
          exact Finset.mem_sdiff.mpr ⟨hsub r he.1,he.2⟩)
        (fun r hr=>hUcard r (hTsub hr)) hTN
      refine hb.trans ?_
      unfold ω
      rw [hSF q hqF]
      have hpw:(∏ j∈F.erase q,(1+2/((S j).card:ℝ)))=
          ∏ j∈F.erase q,(1+2/((availableAfterActive p R a code i y j).card:ℝ)) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [hSF j (Finset.mem_of_mem_erase hj)]
      rw [hpw]
      exact hweight q hqF
    · have hnil:T'.filter (fun r=>q∈E r\fixed)=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro r hr
        have he:=Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).2
        exact hqF (Finset.mem_sdiff.mpr ⟨hsub r he.1,he.2⟩)
      rw [hnil,Finset.sum_empty]
      norm_num
  obtain ⟨prime,hprime,hfix',havoid⟩:=
    partial_escape_extend S hs U E v fixed fixedWord hfix hNoFull hav
  have hAvailPrime (q:Prime):prime q∈availableAfterActive p R a code i y q := by
    by_cases hq:q∈Bsmall
    · have hqsmall:¬constructionLargePrime large q:=(Finset.mem_filter.mp hq).2
      have hnot:∀ j:{j:Fin b // j≤ i},large j.val≠q.1:=fun j hj=>hqsmall ⟨j.val,hj⟩
      rw [availableAfterActive_untested p R a code i y q hnot]
      have hmem:=hprime q
      rw [show S q={small q} by simp [S,hq]] at hmem
      rw [Finset.mem_singleton.mp hmem]
      exact hsmall q hq
    · by_cases hqfix:q∈fixed
      · rw [hfix' q hqfix]
        exact hchosen q hqfix
      · exact hSF q (Finset.mem_sdiff.mpr ⟨(hSL q).mpr hq,hqfix⟩) ▸ hprime q
  have hsw0 (j:Fin b):∃ y'∈actualSwitchSurvivors p R a j z,
      (j≠i → ∀ r∈R∩allSwitchPrimeRows j,y'≠a r (.switch j)) := by
    by_cases hj:j=i
    · subst j
      exact ⟨y,hy,fun hn=>False.elim (hn rfl)⟩
    · obtain ⟨y',hy',ha⟩:=inactiveSwitch_choice p R a j z (hinactive j hj) (hcost j)
      exact ⟨y',hy',fun _=>ha⟩
  choose sw0 hs0 ha0 using hsw0
  let sw:=Function.update sw0 i y
  have hsw (j:Fin b):sw j∈actualSwitchSurvivors p R a j z := by
    by_cases hj:j=i
    · subst j
      simpa [sw] using hy
    · rw [show sw j=sw0 j from Function.update_of_ne hj y sw0]
      exact hs0 j
  refine actual_control_escape p R a z hz code (fun j q=>prime ⟨j,q⟩) ?_ sw hsw ?_ ?_
  · intro j q
    exact (Finset.mem_sdiff.mp (hAvailPrime ⟨j,q⟩)).1
  · intro j k q r hr
    by_cases he:j=i
    · subst j
      have hh:r∈R∩switchRowsAtPrime i (⟨large k.val,q⟩:Prime) := by
        rw [switchRowsAtPrime_exact]
        exact hr
      have havoid:=availableAfterActive_avoids p R a code i y _ _ (hAvailPrime ⟨large k.val,q⟩) r hh
      simpa [sw] using havoid
    · left
      rw [show sw j=sw0 j from Function.update_of_ne he y sw0]
      apply ha0 j he r
      refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hr).1,?_⟩
      exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,Finset.mem_biUnion.mpr
        ⟨q,Finset.mem_univ _,(Finset.mem_inter.mp hr).2⟩⟩
  · intro r hr
    by_contra hn
    have hh:∀ q∈patternPrimeSet r,prime q=a (.inl r) (.prime q.1 q.2) := by
      intro q hq
      by_contra he
      exact hn ⟨q,hq,he⟩
    have hrT:r∈retainedPatterns R:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩
    have hrU:r∈U := by
      apply (mem_compatibleRows _ _ _ _ _ _).mpr
      refine ⟨hrT,?_⟩
      intro q hq
      have hq':=Finset.mem_inter.mp hq
      have hm:=hprime q
      have hqB:q∈Bsmall:=hq'.2
      rw [show S q={small q} by unfold S;rw [ite_eq_left hqB]] at hm
      exact (Finset.mem_singleton.mp hm).symm.trans (hh q hq'.1)
    exact havoid r hrU (fun q hq=>hh q (Finset.mem_filter.mp hq).1)

end Active
end Erdos1189
