module
public import Erdos1189.PhysicalTestHit
public import Erdos1189.TestSlotsProbability
public import Erdos1189.LocalCodeCongr
public import Erdos1189.GlobalSampleSupport
public import Erdos1189.IndependentExtraEvent
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- The actual slot-forcing probability conclusion for one fixed
active test and any allowed large-code selections whose last bin
restricts q. The small histories are sampled by the original physical
code/reserve law; earlier fully fixed labels are excluded pointwise
by their actual spare choices; the independent final symbol is uniform
on the actual surviving alphabet. All candidate labels must be
retained with sole small reservations, and that alphabet has exactly
W_i^* symbols. -/
theorem physical_test_slots {I:Type*} [Fintype I] [DecidableEq I]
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
    (largeCode:∀ j,ActualBinCodeword p R a j)
    (hlargeUnique:∀ j q q',4*h*(actualCodeSurvivors p R a j q (largeCode j)).card<p j q →
      4*h*(actualCodeSurvivors p R a j q' (largeCode j)).card<p j q' → q=q')
    (q:Q (large i)) (hq:4*h*(actualCodeSurvivors p R a (large i) q (largeCode (large i))).card<p (large i) q)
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
    (hprior:∀ r∈retainedPatterns R,constructionLast r.1< i →
      ∀ q∈patternSmallPrimeSet r,(res q.1 q.2).card=1 ∧ a (.inl r) (.prime q.1 q.2)∈res q.1 q.2)
    (hcard:∀ r∈retainedPatterns R,r.1.val.card≤h)
    (N:ℕ) (X:ℝ) (hX:2≤X)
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
    (hQ:∀ j,0<Fintype.card (Q j)) (hqx:(p (large i) q:ℝ)≤X)
    (hnx:∀ r:TestCandidate (Q:=Q) w i,(Fintype.card (SmallTypeTuple (Q:=Q) r.1.1.val):ℝ)≤X)
    (dummy:∀ j,Q j)
    (hcover:RowCovers constructionRowSupport R a) :
    (availableAfterActive p R a largeCode i y ⟨large i,q⟩).card=constructionWstar w i ∧
    ∀ r:TestCandidate (Q:=Q) w i,
      let row:=testCandidateRow (chosenRestrictedPrime p R a largeCode) dummy r
      row∈retainedPatterns R ∧ ∀ q∈patternSmallPrimeSet row,
        (res q.1 q.2).card=1 ∧ a (.inl row) (.prime q.1 q.2)∈res q.1 q.2 := by
  let P:=ConstructionPrime I Q
  let Code:=fun j=>ActualBinCodeword p R a j
  let S:=fun j q (v:Code j)=>actualCodeSurvivors p R a j q v
  let Hist:=∀ j,↥(T j)
  let Z:=Hist × (∀ q:P,Fin (p q.1 q.2))
  let A:=availableAfterActive p R a largeCode i y ⟨large i,q⟩
  have hAspare:constructionWstar w i≤A.card:=by
    unfold A
    rw [availableAfterActive_tested p R a largeCode i y ⟨i,le_rfl⟩ q]
    have hh:=activePrimeAlphabet_spare p R a i ⟨i,le_rfl⟩ q (largeCode (large i)) y
      (actual_code_survivors_ge p R a (large i) q (largeCode (large i)) D (hd i q) (hDc i q)) (hW i).2
    simpa using hh
  have hApos:A.Nonempty:=Finset.card_pos.mp ((hW i).1.trans_le hAspare)
  have hAP:(A.card:ℝ)≤(p (large i) q:ℝ):=by
    exact_mod_cast (show A.card≤p (large i) q by simpa using Finset.card_le_univ A)
  have hAx:(A.card:ℝ)≤X:=hAP.trans hqx
  let m:Z → ℝ:=fun v=>globalCodeMass T v.1*finiteProductMass (globalSymbolMass T p small t' res S v.1) v.2
  let dMass:=uniformDigitMass A
  let M:Z×Fin (p (large i) q) → ℝ:=fun v=>m v.1*dMass v.2
  let bad:Z → Prop:=fun v=>∃ J:Finset P,N<((smallCompatiblePatterns p R a v.2).filter (fun r=>patternLargePrimeSet r=J)).card
  let row:TestCandidate (Q:=Q) w i → ConstructionPattern Q w:=testCandidateRow (chosenRestrictedPrime p R a largeCode) dummy
  let hit:TestCandidate (Q:=Q) w i → Z×Fin (p (large i) q) → Prop:=fun r v=>
    candidateSimpleHit (retainedPatterns R) (row r) (patternSmallPrimeSet (row r))
      (fun q=>a (.inl (row r)) (.prime q.1 q.2)) (a (.inl (row r)) (.prime (large i) q)) (v.1.2,v.2)
  let defective:TestCandidate (Q:=Q) w i → Prop:=fun r=>
    row r∉retainedPatterns R ∨ ∃ q∈patternSmallPrimeSet (row r),
      ¬((res q.1 q.2).card=1 ∧ a (.inl (row r)) (.prime q.1 q.2)∈res q.1 q.2)
  have hm0 (v:Z):0≤m v:=mul_nonneg (globalCodeMass_nonneg T v.1)
    (finiteProductMass_nonneg _ (globalSymbolMass_nonneg T p small t' res S v.1) v.2)
  have hd0 (v:Fin (p (large i) q)):0≤dMass v:=uniformDigitMass_nonneg A v
  have hdtotal:∑ v:Fin (p (large i) q),dMass v=1:=uniformDigitMass_total A (Finset.card_pos.mpr hApos)
  have hmtotal:∑ v:Z,m v=1 := by
    rw [Fintype.sum_prod_type]
    unfold m
    simp only [←Finset.mul_sum]
    have hh (z:Hist):∑ v:∀ q:P,Fin (p q.1 q.2),
        finiteProductMass (globalSymbolMass T p small t' res S z) v=1 :=
      finiteProductMass_total _ (globalSymbolMass_total T p small t' res S (fun j q=>hp ⟨j,q⟩) hA z)
    simp only [hh,mul_one]
    exact globalCodeMass_total T hT
  have hMtotal:∑ v:Z×Fin (p (large i) q),M v=1 := by
    rw [Fintype.sum_prod_type]
    unfold M
    simp only [←Finset.mul_sum,hdtotal,mul_one,hmtotal]
  have hMbad:(∑ v:Z×Fin (p (large i) q),@ite ℝ (bad v.1) (Classical.propDecidable (bad v.1)) (M v) 0)≤X⁻¹^4 := by
    have hBase:(∑ v:Z,if bad v then m v else 0)≤X⁻¹^4:=by
      exact hbad
    have heBase:(∑ v:Z,@ite ℝ (bad v) (Classical.propDecidable (bad v)) (m v) 0) =
        (∑ v:Z,if bad v then m v else 0) := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv:bad v
      · simp only [ite_eq_left hv]
      · simp only [ite_eq_right hv]
    have he:(∑ v:Z×Fin (p (large i) q),@ite ℝ (bad v.1) (Classical.propDecidable (bad v.1)) (M v) 0) =
        (∑ v:Z,@ite ℝ (bad v) (Classical.propDecidable (bad v)) (m v) 0):=
      independent_extra_event (Z:=Z) (D:=Fin (p (large i) q)) m dMass bad hdtotal
    exact he.trans_le (heBase.trans_le hBase)
  have hPoint (v:Z×Fin (p (large i) q)) (hv:0<M v) (hbad':¬bad v.1):∃ r,hit r v := by
    have hlast:v.2∈A:=by
      by_contra hn
      have he:dMass v.2=0:=by simp [dMass,uniformDigitMass,hn]
      change 0<m v.1*dMass v.2 at hv
      rw [he,mul_zero] at hv
      exact (lt_irrefl _ hv)
    have hmpos:0<m v.1:=by
      by_contra hn
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (hd0 v.2))) hv
    have hμpos:0<finiteProductMass (globalSymbolMass T p small t' res S v.1.1) v.1.2:=by
      by_contra hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (globalCodeMass_nonneg T v.1.1)
        (le_of_not_gt hn))) hmpos
    let code:∀ j,Code j:=fun j=>if j∈small then (v.1.1 j).val else largeCode j
    have hcsmall (j:I) (hj:j∈small):code j=(v.1.1 j).val:=ite_eq_left hj
    have hclarge (j:Fin b):code (large j)=largeCode (large j) :=
      ite_eq_right (fun h=>(hsmallExact (large j)).mp h j rfl)
    have hcodeUnique (j:I) (q q':Q j)
        (h1:4*h*(actualCodeSurvivors p R a j q (code j)).card<p j q)
        (h2:4*h*(actualCodeSurvivors p R a j q' (code j)).card<p j q'):q=q' := by
      by_cases hj:j∈small
      · rw [hcsmall j hj] at h1 h2
        exact hunique j hj (v.1.1 j) q q' ((hrestr j hj q (v.1.1 j)).mpr h1)
          ((hrestr j hj q' (v.1.1 j)).mpr h2)
      · simp only [code,hj,ite_false] at h1 h2
        exact hlargeUnique j q q' h1 h2
    have hsmallSupport (q':P) (hq':q'∈allSmallPrimes large):
        v.1.2 q'∈actualCodeSurvivors p R a q'.1 q'.2 (code q'.1) := by
      have hs:(q'.1)∈small:=(hsmallExact _).mpr (fun k h=>(Finset.mem_filter.mp hq').2 ⟨k,h⟩)
      rw [hcsmall _ hs]
      exact globalSmall_sample_support T p small t' res S hres v.1.1 v.1.2 hμpos q' hs
    have hpriorChoice (r:ConstructionPattern Q w) (hr:r∈retainedPatterns R)
        (hlt:constructionLast r.1< i) (q':P) (hq':q'∈patternSmallPrimeSet r)
        (he:v.1.2 q'=a (.inl r) (.prime q'.1 q'.2)):
        chosenRestrictedPrime p R a code q'.1=some q'.2 := by
      have hs:q'.1∈small:=(hsmallExact _).mpr (fun j hj=>(Finset.mem_filter.mp hq').2 ⟨j,hj⟩)
      have hresv:v.1.2 q'∈res q'.1 q'.2:=he.symm ▸ (hprior r hr hlt q' hq').2
      have htq:=globalSmall_reserved_match T p small t' res S v.1.1 v.1.2 hμpos q' hs hresv
      apply (chosenRestrictedPrime_iff p R a code q'.1 (hcodeUnique q'.1) q'.2).mpr
      rw [hcsmall _ hs]
      exact (hrestr q'.1 hs q'.2 (v.1.1 q'.1)).mp htq
    have hd' (q':P) (hq':q'∈allLargePrimes large):
        D≤(actualCodeSurvivors p R a q'.1 q'.2 (code q'.1)).card := by
      obtain ⟨j,hj⟩:=(Finset.mem_filter.mp hq').2
      obtain ⟨k,r⟩:=q'
      change large j=k at hj
      subst k
      exact actual_code_survivors_ge p R a (large j) r (code (large j)) D (hd j r) (hDc j r)
    have hqFix:(⟨large i,q⟩:P)∈activeFixedPrimes p R a code i :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨i,rfl⟩⟩,
        ⟨⟨i,le_rfl⟩,rfl⟩,by rw [hclarge];exact hq⟩
    have hlast':v.2∈availableAfterActive p R a code i y ⟨large i,q⟩ := by
      rw [availableAfterActive_code_congr p R a code largeCode i y _ (hclarge i)]
      exact hlast
    have hgood (J:Finset P):((smallCompatiblePatterns p R a v.1.2).filter
        (fun r=>patternLargePrimeSet r=J)).card≤N :=
      Nat.le_of_not_gt (fun h=>hbad' ⟨J,h⟩)
    have hPoint':=physical_test_hit_required p R a z hz i y hy hinactive hcost code v.1.2
      hsmallSupport hpriorChoice hcard N hgood hD hW hp hP hd' hcodeUnique C hC hCP hRate dummy hcover
    obtain ⟨r,hr⟩:=hPoint'.2 q hqFix v.2 hlast'
    have hcongr:∀ j,(∃ k:Fin b,large k=j) →
        chosenRestrictedPrime p R a code j=chosenRestrictedPrime p R a largeCode j := by
      intro j hj
      obtain ⟨k,rfl⟩:=hj
      exact chosenRestrictedPrime_code_congr p R a code largeCode (large k) (hclarge k)
    rw [testCandidateRow_congr_large _ _ dummy hcongr] at hr
    exact ⟨r,hr⟩
  have hsmallType (r:TestCandidate (Q:=Q) w i):smallTypeBins r.1.1.val⊆small :=
    fun j hj=>(hsmallExact j).mpr (Finset.mem_filter.mp hj).2
  have hBound (r:TestCandidate (Q:=Q) w i):
      (∑ v:Z×Fin (p (large i) q),@ite ℝ (hit r v) (Classical.propDecidable (hit r v)) (M v) 0)≤
        1/((A.card:ℝ)*(Fintype.card (SmallTypeTuple (Q:=Q) r.1.1.val):ℝ)) ∧
      (defective r → (∑ v:Z×Fin (p (large i) q),@ite ℝ (hit r v) (Classical.propDecidable (hit r v)) (M v) 0)≤
        1/(2*(A.card:ℝ)*(Fintype.card (SmallTypeTuple (Q:=Q) r.1.1.val):ℝ))) :=
    test_candidate_hit_mass_bound i T p small t' res S hT (fun j q=>hp ⟨j,q⟩) hQ hA hM hHalf
      (chosenRestrictedPrime p R a largeCode) dummy (retainedPatterns R)
      (fun r q=>a (.inl r) (.prime q.1 q.2)) A hApos
      (fun r=>a (.inl r) (.prime (large i) q)) r (hsmallType r)
  obtain ⟨hsize,hforce⟩:=original_test_slots_forced w i hQ X hX A.card (Finset.card_pos.mpr hApos)
    hAx hAspare hnx M (fun v=>mul_nonneg (hm0 v.1) (hd0 v.2)) hMtotal (fun v=>bad v.1) hit
    defective hMbad hPoint (fun r=>(hBound r).1) (fun r=>(hBound r).2)
  refine ⟨hsize,?_⟩
  intro r
  refine ⟨by_contra (fun h=>hforce r (Or.inl h)),?_⟩
  intro q hq
  by_contra h
  exact hforce r (Or.inr ⟨q,hq,h⟩)

end Erdos1189
