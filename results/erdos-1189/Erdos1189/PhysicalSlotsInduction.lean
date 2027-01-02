module
public import Erdos1189.PhysicalTestSlots
public import Erdos1189.LargeCodeExtension

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- The original induction over the ordered last large bin. It first
rules out an unrestricted codeword at that bin, using an actual good
sample and a physical test hit, then varies the genuine bijective large
code choices to test every original labelled tuple. Thus all original
pattern rows are retained with sole small reservations, and every
actual large bin has the required full surviving-codeword bijection. -/
theorem physical_slots_induction {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ}
    (p:∀ a,Q a → ℕ)
    (R:Finset (ConstructionRow w root s t l D c (constructionWstar w)))
    (a:ConstructionRow w root s t l D c (constructionWstar w) → Word (constructionAlphabet root s t p))
    (eRoot:↥(actualRootSurvivors p R a)≃Fin b)
    (hRoot:∀ z i,2*(actualSwitchSurvivors p R a i z.val).card<t i↔eRoot z=i)
    (hcost:∀ i',2*(∑ j:{j:Fin b // j≤ i'},(∑ _q:Q (large j.val),
      (D-constructionWstar w j.val-(if j.val< i' then 1 else 0))))<t i')
    (hs:∀ j v,l j≤s j v) (hl:∀ j,0<l j)
    (hQcode:∀ j,Fintype.card (Q j)=(l j)^h)
    (hc:∀ j q,(∑ v,c j q v)≤p j q)
    (hbig:∀ j q v,2*p j q<4*h*c j q v)
    (small:Finset I) (hsmallExact:∀ j,j∈small↔∀ k:Fin b,large k≠j)
    (T:∀ j:I,Finset (ActualBinCodeword p R a j))
    (t':∀ j,Q j → Option (↥(T j))) (res:∀ j q,Finset (Fin (p j q)))
    (hT:∀ j,(T j).Nonempty)
    (hrestr:∀ j∈small,∀ q v,t' j q=some v↔
      4*h*(actualCodeSurvivors p R a j q v.val).card<p j q)
    (hunique:∀ j∈small,∀ v q q',t' j q=some v → t' j q'=some v → q=q')
    (hres:∀ j∈small,∀ q v,t' j q=some v → res j q⊆actualCodeSurvivors p R a j q v.val)
    (hA:∀ j∈small,∀ q v,(reservedAlphabet (t' j q) (res j q)
      (fun z:↥(T j)=>actualCodeSurvivors p R a j q z.val) v).Nonempty)
    (hM:∀ j∈small,∀ q a',
      reservationMarginal (t' j q) (res j q) (fun v:↥(T j)=>actualCodeSurvivors p R a j q v.val) a'≤
        1/(Fintype.card (Q j):ℝ))
    (hHalf:∀ j∈small,∀ q a',¬((res j q).card=1 ∧ a'∈res j q) →
      reservationMarginal (t' j q) (res j q) (fun v:↥(T j)=>actualCodeSurvivors p R a j q v.val) a'≤
        1/(2*(Fintype.card (Q j):ℝ)))
    (history:∀ j,↥(T j)) (smallWord:∀ q:ConstructionPrime I Q,Fin (p q.1 q.2))
    (hpos:0<finiteProductMass (globalSymbolMass T p small t' res
      (fun j q v=>actualCodeSurvivors p R a j q v) history) smallWord)
    (hcard:∀ r∈retainedPatterns R,r.1.val.card≤h)
    (N:ℕ) (X:ℝ) (hX:2≤X)
    (hgood:∀ J:Finset (ConstructionPrime I Q),
      ((smallCompatiblePatterns p R a smallWord).filter (fun r=>patternLargePrimeSet r=J)).card≤N)
    (hbad:let S:=fun j q v=>actualCodeSurvivors p R a j q v
      let μ:=globalSymbolMass T p small t' res S
      (∑ v:(∀ j,↥(T j)) × (∀ q:ConstructionPrime I Q,Fin (p q.1 q.2)),
        if (∃ J:Finset (ConstructionPrime I Q),
            N<((smallCompatiblePatterns p R a v.2).filter (fun r=>patternLargePrimeSet r=J)).card)
        then globalCodeMass T v.1*finiteProductMass (μ v.1) v.2 else 0)≤X⁻¹^4)
    (hD:0<D) (hW:∀ j,0<constructionWstar w j ∧ constructionWstar w j+1≤D)
    (hp:∀ q:ConstructionPrime I Q,0<p q.1 q.2)
    (hP:∀ q∈allLargePrimes large,8*h*D≤p q.1 q.2)
    (hd:∀ j q,D≤p (large j) q)
    (hDc:∀ j q,(∑ v,c (large j) q v)≤p (large j) q-D)
    (C:ℝ) (hC:2/(D:ℝ)≤C)
    (hCP:∀ q∈allLargePrimes large,16*(h:ℝ)/(p q.1 q.2:ℝ)≤C)
    (hRate:(((b+1)^h*N:ℕ):ℝ)*C*Real.exp
      (2*(b:ℝ)/(D:ℝ)+16*(h:ℝ)*(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ)))≤1)
    (hQ:∀ j,0<Fintype.card (Q j)) (hqx:∀ j q,(p (large j) q:ℝ)≤X)
    (hnx:∀ i (r:TestCandidate (Q:=Q) w i),(Fintype.card (SmallTypeTuple (Q:=Q) r.1.1.val):ℝ)≤X)
    (dummy:∀ j,Q j)
    (hcover:RowCovers constructionRowSupport R a) :
    (∀ j:Fin b,∃ e:ActualBinCodeword p R a (large j)≃Q (large j),
      ∀ v q,4*h*(actualCodeSurvivors p R a (large j) q v).card<p (large j) q↔e v=q) ∧
    ∀ r:ConstructionPattern Q w,r∈retainedPatterns R ∧
      ∀ q∈patternSmallPrimeSet r,(res q.1 q.2).card=1 ∧ a (.inl r) (.prime q.1 q.2)∈res q.1 q.2 := by
  let Code:=fun j=>ActualBinCodeword p R a j
  let S:=fun j q (v:Code j)=>actualCodeSurvivors p R a j q v
  let rr:=fun j:Fin b=>(eRoot.symm j).val
  have hrr (j:Fin b):rr j∈actualRootSurvivors p R a:=(eRoot.symm j).property
  have hInactive (j k:Fin b) (hk:k≠j):t k≤2*(actualSwitchSurvivors p R a k (rr j)).card:=by
    apply Nat.le_of_not_gt
    intro ha
    exact hk (((hRoot (eRoot.symm j) k).mp ha).symm.trans (eRoot.apply_symm_apply j))
  have hSwitchNonempty (j:Fin b):(actualSwitchSurvivors p R a j (rr j)).Nonempty := by
    have hactive:2*(actualSwitchSurvivors p R a j (rr j)).card<t j:=
      (hRoot (eRoot.symm j) j).mpr (eRoot.apply_symm_apply j)
    have htp:0<t j:=by omega
    apply Finset.card_pos.mp
    apply switchSurvivors_pos R (rootSwitchBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c)
      (W:=constructionWstar w) j) (fun r=>a r .root) (fun r=>a r (.switch j)) (rr j)
    rw [rootSwitchBlock_card]
    change t j-1<t j
    omega
  let sw (j:Fin b):Fin (t j):=(hSwitchNonempty j).choose
  have hsw (j:Fin b):sw j∈actualSwitchSurvivors p R a j (rr j):=(hSwitchNonempty j).choose_spec
  have hDefault (j:Fin b):∃ v:Code (large j),∀ q q',4*h*(S (large j) q v).card<p (large j) q →
      4*h*(S (large j) q' v).card<p (large j) q' → q=q' := by
    obtain ⟨U,sel,hU,hsel,_⟩:=actual_bin_allowed_code_roster p R a (large j) (hs _) (hl _) (hQcode _) (hc _) (hbig _)
    let v:↥U:=⟨hU.choose,hU.choose_spec⟩
    refine ⟨v.val,?_⟩
    intro q q' hq hq'
    exact Option.some.inj (((hsel v q).mp hq).symm.trans ((hsel v q').mp hq'))
  choose default hdefault using hDefault
  let base:∀ j,Code j:=fun j=>(history j).val
  have hExtendUnique (selected:∀ j:Fin b,Code (large j))
      (hsel:∀ j q q',4*h*(S (large j) q (selected j)).card<p (large j) q →
        4*h*(S (large j) q' (selected j)).card<p (large j) q' → q=q') :
      ∀ j q q',4*h*(S j q (extendLargeCode large selected base j)).card<p j q →
        4*h*(S j q' (extendLargeCode large selected base j)).card<p j q' → q=q' := by
    intro j q q' h1 h2
    by_cases hj:∃ k:Fin b,large k=j
    · obtain ⟨k,rfl⟩:=hj
      rw [extendLargeCode_large] at h1 h2
      exact hsel k q q' h1 h2
    · have hsm:j∈small:=(hsmallExact j).mpr (fun k hk=>hj ⟨k,hk⟩)
      rw [extendLargeCode_small large selected base j (fun k hk=>hj ⟨k,hk⟩)] at h1 h2
      exact hunique j hsm (history j) q q' ((hrestr j hsm q (history j)).mpr h1)
        ((hrestr j hsm q' (history j)).mpr h2)
  have hExtendSmall (selected:∀ j:Fin b,Code (large j)) (q:ConstructionPrime I Q)
      (hq:q∈allSmallPrimes large):
      smallWord q∈S q.1 q.2 (extendLargeCode large selected base q.1) := by
    have hnot:∀ j:Fin b,large j≠q.1:=fun j hj=>(Finset.mem_filter.mp hq).2 ⟨j,hj⟩
    have hsm:q.1∈small:=(hsmallExact _).mpr hnot
    rw [extendLargeCode_small large selected base q.1 hnot]
    exact globalSmall_sample_support T p small t' res S hres history smallWord hpos q hsm
  let PropBin (j:Fin b):Prop:=
    (∃ e:Code (large j)≃Q (large j),∀ v q,4*h*(S (large j) q v).card<p (large j) q↔e v=q) ∧
    (∀ r:ConstructionPattern Q w,constructionLast r.1=j →
      r∈retainedPatterns R ∧ ∀ q∈patternSmallPrimeSet r,
        (res q.1 q.2).card=1 ∧ a (.inl r) (.prime q.1 q.2)∈res q.1 q.2)
  have hAll:∀ j:Fin b,PropBin j := by
    intro i
    induction i using Fin.strong_induction_on with
    | _ i ih =>
      have hprior:∀ r∈retainedPatterns R,constructionLast r.1< i →
          ∀ q∈patternSmallPrimeSet r,(res q.1 q.2).card=1 ∧ a (.inl r) (.prime q.1 q.2)∈res q.1 q.2 :=
        fun r _ hlt=>(ih _ hlt).2 r rfl |>.2
      have hNoFree:¬∃ v:Code (large i),∀ q,¬(4*h*(S (large i) q v).card<p (large i) q) := by
        rintro ⟨free,hfree⟩
        let selected:=Function.update default i free
        have hsel (j:Fin b) (q q':Q (large j))
            (h1:4*h*(S (large j) q (selected j)).card<p (large j) q)
            (h2:4*h*(S (large j) q' (selected j)).card<p (large j) q'):q=q' := by
          by_cases hj:j=i
          · subst j
            exact False.elim (hfree q (by simpa [selected] using h1))
          · rw [show selected j=default j from Function.update_of_ne hj free default] at h1 h2
            exact hdefault j q q' h1 h2
        let code:=extendLargeCode large selected base
        have hpriorChoice (r:ConstructionPattern Q w) (hr:r∈retainedPatterns R)
            (hlt:constructionLast r.1< i) (q:ConstructionPrime I Q) (hq:q∈patternSmallPrimeSet r)
            (he:smallWord q=a (.inl r) (.prime q.1 q.2)):
            chosenRestrictedPrime p R a code q.1=some q.2 := by
          have hnot:∀ j:Fin b,large j≠q.1:=fun j hj=>(Finset.mem_filter.mp hq).2 ⟨j,hj⟩
          have hsm:q.1∈small:=(hsmallExact _).mpr hnot
          have hresv:smallWord q∈res q.1 q.2:=he.symm ▸ (hprior r hr hlt q hq).2
          have hrestrict:=globalSmall_reserved_match T p small t' res S history smallWord hpos q hsm hresv
          apply (chosenRestrictedPrime_iff p R a code q.1 (hExtendUnique selected hsel q.1) q.2).mpr
          unfold code
          rw [extendLargeCode_small large selected base q.1 hnot]
          exact (hrestr q.1 hsm q.2 (history q.1)).mp hrestrict
        have hDcode (q:ConstructionPrime I Q) (hq:q∈allLargePrimes large):
            D≤(S q.1 q.2 (code q.1)).card := by
          obtain ⟨j,hj⟩:=(Finset.mem_filter.mp hq).2
          obtain ⟨k,q⟩:=q
          change large j=k at hj
          subst k
          exact actual_code_survivors_ge p R a (large j) q _ D (hd j q) (hDc j q)
        obtain ⟨⟨q,hq⟩,_⟩:=physical_test_hit_required p R a (rr i) (hrr i) i (sw i) (hsw i)
          (hInactive i) hcost code smallWord (hExtendSmall selected) hpriorChoice hcard N hgood
          hD hW hp hP hDcode (hExtendUnique selected hsel) C hC hCP hRate dummy hcover
        have hq':= (Finset.mem_filter.mp hq).2.2
        unfold code at hq'
        rw [extendLargeCode_large] at hq'
        exact hfree q (by simpa [selected] using hq')
      have hThis:∃ e:Code (large i)≃Q (large i),∀ v q,4*h*(S (large i) q v).card<p (large i) q↔e v=q := by
        rcases actual_bin_bijection p R a (large i) (hs _) (hQcode _) (hc _) (hbig _) with h|h
        · exact False.elim (hNoFree h)
        · exact h
      refine ⟨hThis,?_⟩
      intro r hr
      have hchoose (j:Fin b):∃ v:Code (large j),
          (∀ q q',4*h*(S (large j) q v).card<p (large j) q →
            4*h*(S (large j) q' v).card<p (large j) q' → q=q') ∧
          (∀ hj:large j∈r.1.val,4*h*(S (large j) (r.2.1 ⟨large j,hj⟩) v).card<
            p (large j) (r.2.1 ⟨large j,hj⟩)) := by
        by_cases hj:large j∈r.1.val
        · have hji:j≤ i:=hr ▸ constructionLast_ge r.1 j hj
          have he:∃ e:Code (large j)≃Q (large j),∀ v q,4*h*(S (large j) q v).card<p (large j) q↔e v=q := by
            rcases lt_or_eq_of_le hji with hlt|he
            · exact (ih j hlt).1
            · subst j
              exact hThis
          obtain ⟨e,he⟩:=he
          let v:=e.symm (r.2.1 ⟨large j,hj⟩)
          refine ⟨v,?_,?_⟩
          · intro q q' h1 h2
            exact ((he v q).mp h1).symm.trans ((he v q').mp h2)
          · intro hj'
            exact (he _ _).mpr (e.apply_symm_apply _)
        · exact ⟨default j,hdefault j,fun h=>False.elim (hj h)⟩
      choose selected hsel using hchoose
      let largeCode:=extendLargeCode large selected base
      have hlargeUnique:=hExtendUnique selected (fun j=>(hsel j).1)
      let q:Q (large i):=r.2.1 ⟨large i,hr ▸ constructionLast_mem r.1⟩
      have hq:4*h*(S (large i) q (largeCode (large i))).card<p (large i) q := by
        unfold largeCode
        rw [extendLargeCode_large]
        exact (hsel i).2 _
      obtain ⟨_,hforced⟩:=physical_test_slots p R a (rr i) (hrr i) i (sw i) (hsw i) (hInactive i)
        hcost largeCode hlargeUnique q hq small hsmallExact T t' res hT hrestr hunique hres hA hM hHalf hprior
        hcard N X hX hbad hD hW hp hP hd hDc C hC hCP hRate hQ (hqx i q) (hnx i) dummy hcover
      have htuple (j:↥r.1.val) (hj:j.val∉smallTypeBins r.1):
          chosenRestrictedPrime p R a largeCode j.val=some (r.2.1 j) := by
        have he:∃ k:Fin b,large k=j.val:=by
          by_contra hn
          exact hj (Finset.mem_filter.mpr ⟨j.property,fun k hk=>hn ⟨k,hk⟩⟩)
        obtain ⟨k,hk⟩:=he
        have hkr:large k∈r.1.val:=hk.symm ▸ j.property
        have hq':4*h*(S (large k) (r.2.1 ⟨large k,hkr⟩) (largeCode (large k))).card<
            p (large k) (r.2.1 ⟨large k,hkr⟩) := by
          unfold largeCode
          rw [extendLargeCode_large]
          exact (hsel k).2 hkr
        have hh:chosenRestrictedPrime p R a largeCode (large k)=some (r.2.1 ⟨large k,hkr⟩):=
          (chosenRestrictedPrime_iff p R a largeCode (large k) (hlargeUnique _) _).mpr hq'
        have he: (⟨large k,hkr⟩:↥r.1.val)=j:=Subtype.ext hk
        exact (congrArg (fun j:↥r.1.val=>chosenRestrictedPrime p R a largeCode j.val=some (r.2.1 j)) he) ▸ hh
      obtain ⟨cand,hcand⟩:=testCandidateRow_complete i (chosenRestrictedPrime p R a largeCode) dummy r hr htuple
      simpa only [hcand] using hforced cand
  exact ⟨fun j=>(hAll j).1,fun r=>(hAll (constructionLast r.1)).2 r rfl⟩

end Erdos1189
