module
public import Erdos1189.GlobalSmallSampleLaw
public import Erdos1189.BinCodeRoster
public import Erdos1189.SmallBinPriority
public import Erdos1189.ActualCommonGoodSample

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- All actual code sample rosters, reservations, and the common
conditional support laws, produced bin-by-bin from arbitrary retained
physical code rows. Large bins here are unobserved dummy choices;
the actual large choices are made independently later. -/
theorem physical_global_sample_rosters {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
    (p:∀ a,Q a → ℕ) (R:Finset (ConstructionRow w root s t l D c W))
    (a:ConstructionRow w root s t l D c W → Word (constructionAlphabet root s t p))
    (small:Finset I) (n:I → ℕ) (hh:0<h) (hn:∀ i,0<n i)
    (hs:∀ i v,l i≤s i v) (hl:∀ i,0<l i)
    (hQ:∀ i,Fintype.card (Q i)=(l i)^h) (hnQ:∀ i,Fintype.card (Q i)=n i)
    (hc:∀ i q,(∑ v,c i q v)<p i q) (hbig:∀ i q v,2*p i q<4*h*c i q v)
    (hP:∀ i∈small,∀ q,16*h*n i≤p i q) :
    let Code:=fun i=>ActualBinCodeword p R a i
    let S:=fun i q (z:Code i)=>actualCodeSurvivors p R a i q z
    ∃ (T:∀ i,Finset (Code i)) (t':∀ i,Q i → Option (↥(T i)))
      (res:∀ i q,Finset (Fin (p i q))),
      (∀ i,(T i).Nonempty) ∧
      (∀ i∈small,∀ q z,t' i q=some z↔4*h*(S i q z.val).card<p i q) ∧
      (∀ i∈small,∀ q,t' i q=none → res i q=∅) ∧
      (∀ i∈small,∀ q z,t' i q=some z → Fintype.card (↥(T i))=n i ∧
        res i q⊆S i q z.val ∧ (res i q).card=min 2 (S i q z.val).card) ∧
      (∀ i∈small,∀ q z,2*n i≤(S i q z.val\res i q).card ∨ t' i q=some z) ∧
      (∀ i∈small,∀ q z,(reservedAlphabet (t' i q) (res i q) (fun y:↥(T i)=>S i q y.val) z).Nonempty) ∧
      (∀ i∈small,∀ z q q',t' i q=some z → t' i q'=some z → q=q') ∧
      (∀ i∈small,(∃ z:Code i,∀ q,¬(4*h*(S i q z).card<p i q)) → ∀ q,t' i q=none) := by
  let Code:=fun i=>ActualBinCodeword p R a i
  let S:=fun i q (z:Code i)=>actualCodeSurvivors p R a i q z
  have hlocal (i:I):∃ (T:Finset (Code i)) (t':Q i → Option (↥T))
      (res:∀ q,Finset (Fin (p i q))),T.Nonempty ∧
      (i∈small → (∀ q z,t' q=some z↔4*h*(S i q z.val).card<p i q) ∧
      (∀ q,t' q=none → res q=∅) ∧
      (∀ q z,t' q=some z → Fintype.card (↥T)=n i ∧
        res q⊆S i q z.val ∧ (res q).card=min 2 (S i q z.val).card) ∧
      (∀ q z,2*n i≤(S i q z.val\res q).card ∨ t' q=some z) ∧
      (∀ q z,(reservedAlphabet (t' q) (res q) (fun y:↥T=>S i q y.val) z).Nonempty) ∧
      (∀ z q q',t' q=some z → t' q'=some z → q=q') ∧
      ((∃ z:Code i,∀ q,¬(4*h*(S i q z).card<p i q)) → ∀ q,t' q=none)) := by
    by_cases hi:i∈small
    · obtain ⟨T,t',res,hT,hrestr,h0,hres,hfree,havail,hunique,hpriority⟩:=
        small_bin_sample_uid_priority (S i) h (n i) hh (hn i) (hnQ i) (hP i hi)
          (fun q z=>actual_code_survivors_pos p R a i q z (hc i q))
          (actual_bin_bijection p R a i (hs i) (hQ i) (fun q=>(hc i q).le) (hbig i))
      exact ⟨T,t',res,hT,fun _=>⟨hrestr,h0,hres,hfree,havail,hunique,hpriority⟩⟩
    · obtain ⟨T,_,hT,_,_⟩:=actual_bin_allowed_code_roster p R a i (hs i) (hl i) (hQ i)
        (fun q=>(hc i q).le) (hbig i)
      exact ⟨T,(fun _=>none),(fun _=>∅),hT,fun h=>False.elim (hi h)⟩
  choose T t' res hT hrest using hlocal
  refine ⟨T,t',res,hT,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun i hi=>(hrest i hi).1
  · exact fun i hi=>(hrest i hi).2.1
  · exact fun i hi=>(hrest i hi).2.2.1
  · exact fun i hi=>(hrest i hi).2.2.2.1
  · exact fun i hi=>(hrest i hi).2.2.2.2.1
  · exact fun i hi=>(hrest i hi).2.2.2.2.2.1
  · exact fun i hi=>(hrest i hi).2.2.2.2.2.2

end Erdos1189
