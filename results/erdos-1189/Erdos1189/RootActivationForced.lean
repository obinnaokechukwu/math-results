module
public import Erdos1189.PhysicalGlobalSample
public import Erdos1189.LargeAlphabetWeight
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Actual no-active-switch contradiction, with all probabilistic and
local weight receipts derived from the physical arbitrary-reassignment
roster. The remaining hypotheses are only the explicit numerical
bounds established by the manuscript parameter estimates. -/
theorem physical_root_requires_active {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
    (p:∀ a,Q a → ℕ) (R:Finset (ConstructionRow w root s t l D c W))
    (a:ConstructionRow w root s t l D c W → Word (constructionAlphabet root s t p))
    (hh:0<h) (hD:0<D)
    (hs:∀ i v,l i≤s i v) (hl:∀ i,0<l i)
    (hQ:∀ i,Fintype.card (Q i)=(l i)^h)
    (hp:∀ i q,0<p i q) (hc:∀ i q,(∑ v,c i q v)<p i q)
    (hbig:∀ i q v,2*p i q<4*h*c i q v)
    (hP:∀ i,(∀ j:Fin b,large j≠i) → ∀ q,16*h*(l i)^h≤p i q)
    (hDp:∀ j q,D≤p (large j) q)
    (hDc:∀ j q,(∑ v,c (large j) q v)≤p (large j) q-D)
    (hcost:∀ i,2*(∑ j:{j:Fin b // j≤ i},(∑ _q:Q (large j.val),
      (D-W j.val-(if j.val< i then 1 else 0))))<t i)
    (m:ℕ) (hcard:∀ r∈retainedPatterns R,r.1.val.card≤h)
    (hprime:∀ q:ConstructionPrime I Q,(p q.1 q.2).Prime)
    (hinj:Function.Injective (fun q:ConstructionPrime I Q=>p q.1 q.2))
    (hprod:∀ r∈retainedPatterns R,(∏ q∈patternLargePrimeSet r,p q.1 q.2)≤x)
    (H L:ℝ) (hH:0≤H) (hL:0<L)
    (hmoment:(Fintype.card (Σ A:ConstructionType large u x,Fin (w A)):ℝ)^m*
      (((m*h+1:ℕ):ℝ)+(1+8*(h:ℝ)*(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ))+
        (Fintype.card I:ℝ)))^(m*h)≤H)
    (hbad:(x:ℝ)*H/L^m<1)
    (hfree:L*(2/(D:ℝ))*Real.exp (2*(b:ℝ)/(D:ℝ)+
      8*(h:ℝ)*(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ)))≤1)
    (hcover:RowCovers constructionRowSupport R a)
    (z:↥(actualRootSurvivors p R a)) :
    ∃ i,2*(actualSwitchSurvivors p R a i z.val).card<t i := by
  let small:Finset I:=Finset.univ.filter (fun i=>∀ j:Fin b,large j≠i)
  let n:I → ℕ:=fun i=>(l i)^h
  let Code:=fun i=>ActualBinCodeword p R a i
  let S:=fun i q (z:Code i)=>actualCodeSurvivors p R a i q z
  have hn:∀ i,0<n i:=fun i=>Nat.pow_pos (hl i)
  obtain ⟨T,t',res,hT,hrestr,h0,hres,hfreeSmall,havail,hunique,_hpriority⟩:=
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
  obtain ⟨_,sample,hpos,hgood⟩:=
    actual_common_good_sample p R a codeMass (globalCodeMass_nonneg T) (globalCodeMass_total T hT)
      μ (globalSymbolMass_nonneg T p small t' res S)
      (globalSymbolMass_total T p small t' res S hp havail)
      v (globalMomentWeight_nonneg T p small t' h) hμ m hcard hprime hinj hprod H L hH hL hH' hbad
  have hmpos:0<finiteProductMass (μ sample.1) sample.2:=by
    by_contra hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (globalCodeMass_nonneg T sample.1)
      (le_of_not_gt hn))) hpos
  have hchoose (i:I):∃ z:Code i,
      (i∈small → z=(sample.1 i).val) ∧
      ∀ q q':Q i,4*h*(S i q z).card<p i q → 4*h*(S i q' z).card<p i q' → q=q' := by
    by_cases hi:i∈small
    · refine ⟨(sample.1 i).val,fun _=>rfl,?_⟩
      intro q q' hq hq'
      exact hunique i hi (sample.1 i) q q' ((hrestr i hi q (sample.1 i)).mpr hq)
        ((hrestr i hi q' (sample.1 i)).mpr hq')
    · obtain ⟨U,selected,hU,hsel,_⟩:=actual_bin_allowed_code_roster p R a i (hs i) (hl i) (hQ i)
        (fun q=>(hc i q).le) (hbig i)
      let z:↥U:=⟨hU.choose,hU.choose_spec⟩
      refine ⟨z.val,fun h=>False.elim (hi h),?_⟩
      intro q q' hq hq'
      exact Option.some.inj (((hsel z q).mp hq).symm.trans ((hsel z q').mp hq'))
  choose code hcodeSmall hcodeUnique using hchoose
  have hsmallSupport (q:ConstructionPrime I Q) (hq:q∈allSmallPrimes large):
      sample.2 q∈actualCodeSurvivors p R a q.1 q.2 (code q.1) := by
    have hi:q.1∈small:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j hj=>(Finset.mem_filter.mp hq).2 ⟨j,hj⟩⟩
    have hsub:∀ i∈small,∀ q z,t' i q=some z → res i q⊆S i q z.val :=
      fun i hi q z hz=>(hres i hi q z hz).2.1
    have hmem:=globalSmall_sample_support T p small t' res S hsub sample.1 sample.2 hmpos q hi
    rw [hcodeSmall q.1 hi]
    exact hmem
  let N:=⌊L⌋₊
  have hLN:(N:ℝ)≤L:=Nat.floor_le hL.le
  have hgoodN (J:Finset (ConstructionPrime I Q)):
      ((smallCompatiblePatterns p R a sample.2).filter (fun r=>patternLargePrimeSet r=J)).card≤N :=
    Nat.le_floor (hgood J)
  let F:Finset (ConstructionPrime I Q):=allLargePrimes large
  let Lq:=fun q:ConstructionPrime I Q=>(actualCodeSurvivors p R a q.1 q.2 (code q.1)).card
  have hLq:∀ q∈F,D≤Lq q := by
    intro q hq
    obtain ⟨j,hj⟩:=(Finset.mem_filter.mp hq).2
    obtain ⟨i,r⟩:=q
    change large j=i at hj
    subst i
    exact actual_code_survivors_ge p R a (large j) r (code (large j)) D (hDp j r) (hDc j r)
  obtain ⟨hω,hωsum⟩:=large_alphabet_weight_bound large h D hD p Lq
    (fun q=>hp q.1 q.2) hLq hcodeUnique
  have hweight (q:ConstructionPrime I Q) (hq:q∈F):
      (N:ℝ)*(2/(Lq q:ℝ))*∏ j∈F.erase q,(1+2/(Lq j:ℝ))≤1 := by
    let K:=2*(b:ℝ)/(D:ℝ)+8*(h:ℝ)*(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ))
    have hsum:(∑ j∈F.erase q,2/(Lq j:ℝ))≤K:=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun j _ _=>by positivity)).trans hωsum
    have hpw:=construction_free_product_bound (F.erase q) (fun j=>2/(Lq j:ℝ))
      (fun j _=>by positivity) K hsum
    exact (mul_le_mul (mul_le_mul hLN (hω q hq) (by positivity) hL.le) hpw
      (Finset.prod_nonneg (fun j _=>by positivity)) (by positivity)).trans hfree
  by_contra hn
  have hinactive:∀ i,t i≤2*(actualSwitchSurvivors p R a i z.val).card :=
    fun i=>Nat.le_of_not_gt (fun hi=>hn ⟨i,hi⟩)
  exact (inactive_root_escape p R a z.val z.property code sample.2 hsmallSupport
    (fun i q=>actual_code_survivors_pos p R a i q (code i) (hc i q))
    hinactive hcost N hgoodN hweight) hcover

end Erdos1189
