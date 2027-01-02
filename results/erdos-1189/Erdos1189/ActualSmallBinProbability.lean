module
public import Erdos1189.ControlReassignment
public import Erdos1189.SmallBinProbability

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Exact conditional small-bin sample obtained from the physical
retained arbitrary-reassignment code blocks. The selected code roster
is constructed by the actual bijection alternative, not supplied by
a future chooser. -/
theorem actual_small_bin_sample {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] [∀ a,Fintype (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
    (p:∀ a,Q a → ℕ) (R:Finset (ConstructionRow w root s t l D c W))
    (a:ConstructionRow w root s t l D c W → Word (constructionAlphabet root s t p))
    (A:I) (n:ℕ) (hh:0<h) (hn:0<n)
    (hs:∀ v,l A≤s A v) (hQ:Fintype.card (Q A)=(l A)^h)
    (hnQ:Fintype.card (Q A)=n)
    (hc:∀ q:Q A,(∑ v,c A q v)<p A q)
    (hbig:∀ q:Q A,∀ v,2*p A q<4*h*c A q v)
    (hP:∀ q:Q A,16*h*n≤p A q) :
    let Code:=ActualBinCodeword p R a A
    let S:=fun (q:Q A) (z:Code)=>actualCodeSurvivors p R a A q z
    ∃ (T:Finset Code) (t':Q A → Option (↥T)) (res:∀ q:Q A,Finset (Fin (p A q))),
      T.Nonempty ∧
      (∀ q z,t' q=some z↔4*h*(S q z.val).card<p A q) ∧
      (∀ q,t' q=none → res q=∅) ∧
      (∀ q z,t' q=some z → Fintype.card (↥T)=n ∧
        res q⊆S q z.val ∧ (res q).card=min 2 (S q z.val).card) ∧
      (∀ q z,2*n≤(S q z.val\res q).card ∨ t' q=some z) ∧
      (∀ q z,(reservedAlphabet (t' q) (res q) (fun y:↥T=>S q y.val) z).Nonempty) := by
  apply small_bin_sample _ h n hh hn hnQ hP
  · intro q z
    exact actual_code_survivors_pos p R a A q z (hc q)
  · exact actual_bin_bijection p R a A hs hQ (fun q=>(hc q).le) hbig

/-- Once the actual sample roster of a bin is constructed, its
physical joint law has mass one and the prescribed-symbol probability
is at most 1/n, and at most 1/(2n) unless it is the sole reservation. -/
theorem small_bin_sample_probability_bounds {Code Q:Type*}
    [Fintype Code] [DecidableEq Code] [Fintype Q] [DecidableEq Q]
    {P:Q → ℕ} (S:∀ q:Q,Code → Finset (Fin (P q)))
    (T:Finset Code) (t:Q → Option (↥T)) (R:∀ q:Q,Finset (Fin (P q)))
    (n:ℕ) (hn:0<n) (hT:T.Nonempty)
    (hEmpty:∀ q,t q=none → R q=∅)
    (hReserved:∀ q z,t q=some z → Fintype.card (↥T)=n ∧
      R q⊆S q z.val ∧ (R q).card=min 2 (S q z.val).card)
    (hFree:∀ q z,2*n≤(S q z.val\R q).card ∨ t q=some z)
    (hAvail:∀ q z,(reservedAlphabet (t q) (R q) (fun y:↥T=>S q y.val) z).Nonempty) :
    let mass:=smallBinMass t R (fun q (z:↥T)=>S q z.val)
    (∑ z:(↥T) × (∀ q:Q,Fin (P q)),mass z)=1 ∧
    ∀ q (a:Fin (P q)),
      (∑ z:(↥T) × (∀ q:Q,Fin (P q)),if z.2 q=a then mass z else 0)≤1/(n:ℝ) ∧
      (¬((R q).card=1 ∧ a∈R q) →
      (∑ z:(↥T) × (∀ q:Q,Fin (P q)),if z.2 q=a then mass z else 0)≤1/(2*(n:ℝ))) := by
  let _:Nonempty (↥T):=⟨⟨hT.choose,hT.choose_spec⟩⟩
  refine ⟨smallBinMass_total t R _ hAvail,?_⟩
  intro q a
  rw [smallBinMass_marginal t R _ hAvail q a]
  apply reservationMarginal_bound _ _ _ n hn (hEmpty q)
  · exact fun z hz=>(hReserved q z hz).1
  · intro z hz
    have ha:=Finset.card_pos.mpr (hAvail q z)
    rw [reservedAlphabet,ite_eq_left hz] at ha
    exact ⟨ha,((hReserved q z hz).2.2.trans_le (min_le_left _ _))⟩
  · intro z hz
    exact (hFree q z).resolve_right hz

end Erdos1189
