module
public import Erdos1189.RootActivationForced
public import Erdos1189.PhysicalSlotsInduction
public import Erdos1189.PhysicalEarlierAlphabetExact
public import Erdos1189.PhysicalTableSaturation
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Every arbitrary physical reassignment covering the full word space retains
all original labelled pattern and control rows. The premises are explicit
original numerical roster bounds, not an assumed good sample or force law. -/
theorem physical_control_retained_univ {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ}
    (p:∀ a,Q a → ℕ) (R:Finset (ConstructionRow w root s t l D c (constructionWstar w)))
    (a:ConstructionRow w root s t l D c (constructionWstar w) → Word (constructionAlphabet root s t p))
    (hh:0<h) (hD:0<D)
    (hs:∀ i v,l i≤s i v) (hl:∀ i,0<l i)
    (hQ:∀ i,Fintype.card (Q i)=(l i)^h)
    (hp:∀ i q,0<p i q) (hc:∀ i q,(∑ v,c i q v)<p i q)
    (hbig:∀ i q v,2*p i q<4*h*c i q v)
    (hP:∀ i,(∀ j:Fin b,large j≠i) → ∀ q,16*h*(l i)^h≤p i q)
    (hDp:∀ j q,D≤p (large j) q)
    (hDc:∀ j q,(∑ v,c (large j) q v)≤p (large j) q-D)
    (hcost:∀ i,2*(∑ j:{j:Fin b // j≤ i},(∑ _q:Q (large j.val),
      (D-constructionWstar w j.val-(if j.val< i then 1 else 0))))<t i)
    (m:ℕ) (hcardAll:∀ A:ConstructionType large u x,A.val.card≤h)
    (hprime:∀ q:ConstructionPrime I Q,(p q.1 q.2).Prime)
    (hinj:Function.Injective (fun q:ConstructionPrime I Q=>p q.1 q.2))
    (hprodAll:∀ r:ConstructionPattern Q w,(∏ q∈patternLargePrimeSet r,p q.1 q.2)≤x)
    (H:ℝ) (N:ℕ) (hH:0≤H) (hN:0<N)
    (hmoment:(Fintype.card (Σ A:ConstructionType large u x,Fin (w A)):ℝ)^m*
      (((m*h+1:ℕ):ℝ)+(1+8*(h:ℝ)*(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ))+
        (Fintype.card I:ℝ)))^(m*h)≤H)
    (X:ℝ) (hX:2≤X) (hBadRate:(x:ℝ)*H/(N:ℝ)^m≤X⁻¹^4)
    (hfree:(N:ℝ)*(2/(D:ℝ))*Real.exp (2*(b:ℝ)/(D:ℝ)+
      8*(h:ℝ)*(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ)))≤1)
    (hLargeP:∀ q∈allLargePrimes large,8*h*D≤p q.1 q.2)
    (C:ℝ) (hC:2/(D:ℝ)≤C)
    (hCP:∀ q∈allLargePrimes large,16*(h:ℝ)/(p q.1 q.2:ℝ)≤C)
    (hRate:(((b+1)^h*N:ℕ):ℝ)*C*Real.exp
      (2*(b:ℝ)/(D:ℝ)+16*(h:ℝ)*(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ)))≤1)
    (hqx:∀ j q,(p (large j) q:ℝ)≤X)
    (hnx:∀ i (r:TestCandidate (Q:=Q) w i),(Fintype.card (SmallTypeTuple (Q:=Q) r.1.1.val):ℝ)≤X)
    (hb:b≤root) (ht:∀ i,0<t i)
    (hW:∀ j,0<constructionWstar w j ∧ constructionWstar w j+1<D)
    (hDL:∀ j q,(∑ v,c (large j) q v)=p (large j) q-D)
    (hDS:∀ i,(∀ k:Fin b,large k≠i) → ∀ q,(∑ v,c i q v)=p i q-1)
    (hw:∀ A,0<w A) (dummy:∀ i,Q i)
    (hOccurs:∀ i,(∀ k:Fin b,large k≠i) → ∃ A:ConstructionType large u x,i∈A.val)
    (hPair:∀ j i:Fin b,j< i → u (large j)*u (large i)≤x)
    (hcover:RowCovers constructionRowSupport R a) : R=Finset.univ := by
  have hcard:∀ r∈retainedPatterns R,r.1.val.card≤h:=fun r _=>hcardAll r.1
  have hprod:∀ r∈retainedPatterns R,(∏ q∈patternLargePrimeSet r,p q.1 q.2)≤x:=fun r _=>hprodAll r
  let L:ℝ:=N
  have hL:0<L:=by unfold L;exact_mod_cast hN
  have hXinv:0≤X⁻¹:=inv_nonneg.mpr (by linarith)
  have hXhalf:X⁻¹≤1/2:=by
    rw [←one_div X]
    exact one_div_le_one_div_of_le (by norm_num) hX
  have hbSmall:X⁻¹^4<1:=by
    calc
      _ ≤ (1/2:ℝ)^4:=pow_le_pow_left₀ hXinv hXhalf _
      _ < 1:=by norm_num
  have hbad:(x:ℝ)*H/L^m<1:=hBadRate.trans_lt hbSmall
  obtain ⟨eRoot,hRoot⟩:=actual_switch_bijection p R a hb ht
    (physical_root_requires_active p R a hh hD hs hl hQ hp hc hbig hP hDp hDc hcost
      m hcard hprime hinj hprod H L hH hL hmoment hbad hfree hcover)
  let small:Finset I:=Finset.univ.filter (fun i=>∀ j:Fin b,large j≠i)
  let n:I → ℕ:=fun i=>(l i)^h
  let Code:=fun i=>ActualBinCodeword p R a i
  let S:=fun i q (z:Code i)=>actualCodeSurvivors p R a i q z
  have hn:∀ i,0<n i:=fun i=>Nat.pow_pos (hl i)
  obtain ⟨T,t',res,hT,hrestr,h0,hres,hfreeSmall,havail,hunique,hpriority⟩:=
    physical_global_sample_rosters p R a small n hh hn hs hl hQ hQ hc hbig
      (fun i hi q=>hP i (Finset.mem_filter.mp hi).2 q)
  let codeMass:=globalCodeMass T
  let μ:=globalSymbolMass T p small t' res S
  let v:=globalMomentWeight T p small t' h
  have hRcard:∀ i∈small,∀ q,(res i q).card≤2 := by
    intro i hi q
    cases he:t' i q with
    | none => rw [h0 i hi q he];simp
    | some z => exact ((hres i hi q z he).2.2).trans_le (min_le_left _ _)
  have hFree:∀ i∈small,∀ q (z:↥(T i)),t' i q≠some z→p i q≤4*h*(S i q z.val).card := by
    intro i hi q z hz
    exact Nat.le_of_not_gt (fun hr=>hz ((hrestr i hi q z).mpr hr))
  have hvbound (z:∀ i,↥(T i)):
      (∑ q:ConstructionPrime I Q,v z q)≤
        8*(h:ℝ)*(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ))+(Fintype.card I:ℝ) := by
    have hc':(small.card:ℝ)≤(Fintype.card I:ℝ):=by
      exact_mod_cast (Finset.card_le_univ small)
    exact (globalMomentWeight_sum T p small t' h z (fun i hi q q' z=>hunique i hi z q q')).trans (by linarith)
  have hH' (z:∀ i,↥(T i)):
      (Fintype.card (Σ A:ConstructionType large u x,Fin (w A)):ℝ)^m*
        (((m*h+1:ℕ):ℝ)+(1+∑ q,v z q))^(m*h)≤H := by
    apply le_trans _ hmoment
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀
    · have hnon:0≤∑ q,v z q:=Finset.sum_nonneg (fun q _=>globalMomentWeight_nonneg T p small t' h z q)
      positivity
    · have h:=hvbound z
      linarith
  have hμ:∀ z q y,μ z q y≤v z q :=
    globalMomentWeight_bound T p small t' res S h hh n hn
      (fun i hi q=>hP i (Finset.mem_filter.mp hi).2 q) hp hRcard hFree
  obtain ⟨hBadJ,sample,hpos,hgood⟩:=
    actual_common_good_sample p R a codeMass (globalCodeMass_nonneg T) (globalCodeMass_total T hT)
      μ (globalSymbolMass_nonneg T p small t' res S)
      (globalSymbolMass_total T p small t' res S hp havail)
      v (globalMomentWeight_nonneg T p small t' h) hμ m hcard hprime hinj hprod H L hH hL hH' hbad
  have hmpos:0<finiteProductMass (μ sample.1) sample.2:=by
    by_contra hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (globalCodeMass_nonneg T sample.1)
      (le_of_not_gt hn))) hpos
  have hsmallExact:∀ j,j∈small↔∀ k:Fin b,large k≠j:=by intro j; simp [small]
  have hsub:∀ i∈small,∀ q z,t' i q=some z → res i q⊆S i q z.val:=
    fun i hi q z hz=>(hres i hi q z hz).2.1
  have hMfull (i:I) (hi:i∈small) (q:Q i) (a':Fin (p i q)):
      reservationMarginal (t' i q) (res i q) (fun z:↥(T i)=>S i q z.val) a'≤1/(Fintype.card (Q i):ℝ) ∧
      (¬((res i q).card=1 ∧ a'∈res i q) →
        reservationMarginal (t' i q) (res i q) (fun z:↥(T i)=>S i q z.val) a'≤1/(2*(Fintype.card (Q i):ℝ))) := by
    let :Nonempty (↥(T i)):=⟨⟨(hT i).choose,(hT i).choose_spec⟩⟩
    rw [hQ i]
    apply reservationMarginal_bound _ _ _ (n i) (hn i) (h0 i hi q)
    · exact fun z hz=>(hres i hi q z hz).1
    · intro z hz
      have ha:=Finset.card_pos.mpr (havail i hi q z)
      rw [reservedAlphabet,ite_eq_left hz] at ha
      exact ⟨ha,hRcard i hi q⟩
    · intro z hz
      exact (hfreeSmall i hi q z).resolve_right hz
  have hM:=fun i hi q a'=>(hMfull i hi q a').1
  have hHalf:=fun i hi q a'=>(hMfull i hi q a').2
  have hgoodN (J:Finset (ConstructionPrime I Q)):
      ((smallCompatiblePatterns p R a sample.2).filter (fun r=>patternLargePrimeSet r=J)).card≤N := by
    have he:=hgood J
    unfold L at he
    exact_mod_cast he
  let J:Finset (Finset (ConstructionPrime I Q)):=(retainedPatterns R).image (patternLargePrimeSet (Q:=Q) (w:=w))
  have hEvent (z:∀ q:ConstructionPrime I Q,Fin (p q.1 q.2)):
      (∃ K:Finset (ConstructionPrime I Q),N<((smallCompatiblePatterns p R a z).filter
          (fun r=>patternLargePrimeSet r=K)).card) ↔
      ∃ K:↥J,L<(((smallCompatiblePatterns p R a z).filter
          (fun r=>patternLargePrimeSet r=K.val)).card:ℝ) := by
    constructor
    · rintro ⟨K,hK⟩
      have hh:0<((smallCompatiblePatterns p R a z).filter (fun r=>patternLargePrimeSet r=K)).card:=by omega
      obtain ⟨r,hr⟩:=Finset.card_pos.mp hh
      have hrT:r∈retainedPatterns R:=((mem_compatibleRows _ _ _ _ _ _).mp (Finset.mem_filter.mp hr).1).1
      have hKJ:K∈J:=Finset.mem_image.mpr ⟨r,hrT,(Finset.mem_filter.mp hr).2⟩
      refine ⟨⟨K,hKJ⟩,?_⟩
      unfold L
      exact_mod_cast hK
    · rintro ⟨K,hK⟩
      unfold L at hK
      exact ⟨K.val,by exact_mod_cast hK⟩
  have hBadAll:
      (∑ z:(∀ j,↥(T j)) × (∀ q:ConstructionPrime I Q,Fin (p q.1 q.2)),
        if (∃ K:Finset (ConstructionPrime I Q),N<((smallCompatiblePatterns p R a z.2).filter
            (fun r=>patternLargePrimeSet r=K)).card)
        then globalCodeMass T z.1*finiteProductMass (μ z.1) z.2 else 0)≤X⁻¹^4 := by
    apply le_trans _ hBadRate
    apply le_trans _ hBadJ
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro z _
    by_cases he:∃ K:Finset (ConstructionPrime I Q),N<((smallCompatiblePatterns p R a z.2).filter
        (fun r=>patternLargePrimeSet r=K)).card
    · simp only [ite_eq_left he,actualJointSampleMass,codeMass]
      exact (ite_eq_left ((hEvent z.2).mp he)).symm
    · rw [ite_eq_right he,ite_eq_right (fun h=>he ((hEvent z.2).mpr h))]
  have hWle:∀ j,0<constructionWstar w j ∧ constructionWstar w j+1≤D:=
    fun j=>⟨(hW j).1,(hW j).2.le⟩
  have hQpos:∀ j,0<Fintype.card (Q j):=fun j=>by rw [hQ j];exact Nat.pow_pos (hl j)
  have hp':∀ q:ConstructionPrime I Q,0<p q.1 q.2:=fun q=>hp q.1 q.2
  obtain ⟨hLarge,hSlots⟩:=physical_slots_induction p R a eRoot hRoot hcost hs hl hQ
    (fun i q=>(hc i q).le) hbig small hsmallExact T t' res hT hrestr hunique hsub havail hM hHalf
    sample.1 sample.2 hmpos hcard N X hX hgoodN hBadAll hD hWle hp' hLargeP hDp hDc C hC hCP hRate hQpos hqx hnx dummy hcover
  obtain ⟨hSmall,hSmallRet⟩:=physical_small_code_forced p R a small hsmallExact T t' res h0 hpriority
    (fun i hi q z hz=>(hres i hi q z hz).2.2) hp hs hQ
    (fun i hi=>hDS i ((hsmallExact i).mp hi)) hbig hw dummy
    (fun i hi=>hOccurs i ((hsmallExact i).mp hi)) (fun r=>(hSlots r).2)
  have hAllCode (i:I):∃ e:Code i≃Q i,∀ v q,4*h*(S i q v).card<p i q↔e v=q := by
    by_cases hi:∃ j:Fin b,large j=i
    · obtain ⟨j,rfl⟩:=hi
      exact hLarge j
    · exact hSmall i ((hsmallExact i).mpr (fun j hj=>hi ⟨j,hj⟩))
  choose eCode hCode using hAllCode
  apply physical_table_saturated p R a eRoot hRoot eCode hCode hb hs hl hQ hDp hDL hW dummy
    (fun r=>(Finset.mem_filter.mp (hSlots r).1).2)
    (fun i hi=>hSmallRet i ((hsmallExact i).mpr hi))
  intro i j q v hv y hy
  let selected:∀ k,Code k:=Function.update (fun k=>(eCode k).symm (dummy k)) (large j.val) v
  have hsel: selected (large j.val)=v:=Function.update_self _ _ _
  have hUnique:∀ k q q',4*h*(S k q (selected k)).card<p k q → 4*h*(S k q' (selected k)).card<p k q' → q=q' :=
    fun k q q' h1 h2=>((hCode k _ q).mp h1).symm.trans ((hCode k _ q').mp h2)
  let qi:=eCode (large i) (selected (large i))
  have hqi:4*h*(S (large i) qi (selected (large i))).card<p (large i) qi:=(hCode _ _ _).mpr rfl
  have hqj:4*h*(S (large j.val) q (selected (large j.val))).card<p (large j.val) q:=by rw [hsel]; exact hv
  have hInactive:∀ k≠i,t k≤2*(actualSwitchSurvivors p R a k (eRoot.symm i).val).card:=by
    intro k hk
    exact Nat.le_of_not_gt (fun he=>hk (((hRoot (eRoot.symm i) k).mp he).symm.trans (eRoot.apply_symm_apply i)))
  have hprior:∀ r∈retainedPatterns R,constructionLast r.1< i →
      ∀ q∈patternSmallPrimeSet r,(res q.1 q.2).card=1 ∧ a (.inl r) (.prime q.1 q.2)∈res q.1 q.2 :=
    fun r _ _=>(hSlots r).2
  rw [←hsel,←availableAfterActive_tested p R a selected i y j q]
  rcases lt_or_eq_of_le j.property with hj|hj
  · rw [ite_eq_left hj]
    exact physical_earlier_alphabet_exact p R a (eRoot.symm i).val (eRoot.symm i).property i y hy
      hInactive hcost selected hUnique qi hqi small hsmallExact T t' res hT hrestr hunique hsub havail hM hHalf
      hprior hcard N X hX hBadAll hD hWle hp' hLargeP hDp hDc C hC hCP hRate hQpos (hqx i qi) (hnx i) dummy hcover
      j.val hj q hqj (hPair _ _ hj) (hw _)
  · have he:j=⟨i,le_rfl⟩:=Subtype.ext hj
    cases he
    rw [ite_eq_right (lt_irrefl i),add_zero]
    exact (physical_test_slots p R a (eRoot.symm i).val (eRoot.symm i).property i y hy
      hInactive hcost selected hUnique q hqj small hsmallExact T t' res hT hrestr hunique hsub havail hM hHalf
      hprior hcard N X hX hBadAll hD hWle hp' hLargeP hDp hDc C hC hCP hRate hQpos (hqx i q) (hnx i) dummy hcover).1

end Erdos1189
