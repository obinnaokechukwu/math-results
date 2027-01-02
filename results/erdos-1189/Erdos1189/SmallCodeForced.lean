module
public import Erdos1189.EveryPrimeOccurs
public import Erdos1189.ControlBlockSaturation
public import Erdos1189.CodeUnarySaturation
public import Erdos1189.ControlReassignment
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Once slots have forced every pattern's small prescribed symbol to
be its sole reservation, every actual small prime has a nonempty sole
reservation, hence the free-word-priority rule excludes any
unrestricted surviving codeword. Each small code-prime block must
spend all its physical rows to leave exactly one symbol. -/
theorem physical_small_code_forced {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
    (p:∀ a,Q a → ℕ) (R:Finset (ConstructionRow w root s t l D c W))
    (a:ConstructionRow w root s t l D c W → Word (constructionAlphabet root s t p))
    (small:Finset I) (hsmallExact:∀ j,j∈small↔∀ k:Fin b,large k≠j)
    (T:∀ j:I,Finset (ActualBinCodeword p R a j))
    (t':∀ j,Q j → Option (↥(T j))) (res:∀ j q,Finset (Fin (p j q)))
    (hEmpty:∀ i∈small,∀ q,t' i q=none → res i q=∅)
    (hpriority:∀ i∈small,(∃ z:ActualBinCodeword p R a i,∀ q,
       ¬(4*h*(actualCodeSurvivors p R a i q z).card<p i q)) → ∀ q,t' i q=none)
    (hres:∀ i∈small,∀ q z,t' i q=some z →
      (res i q).card=min 2 (actualCodeSurvivors p R a i q z.val).card)
    (hp:∀ i q,0<p i q) (hs:∀ i v,l i≤s i v)
    (hQ:∀ i,Fintype.card (Q i)=(l i)^h)
    (hc:∀ i∈small,∀ q,(∑ v,c i q v)=p i q-1)
    (hbig:∀ i q v,2*p i q<4*h*c i q v)
    (hw:∀ A,0<w A) (dummy:∀ i,Q i)
    (hOccurs:∀ i∈small,∃ A:ConstructionType large u x,i∈A.val)
    (hslots:∀ r:ConstructionPattern Q w,∀ q∈patternSmallPrimeSet r,
      (res q.1 q.2).card=1 ∧ a (.inl r) (.prime q.1 q.2)∈res q.1 q.2) :
    (∀ i∈small,∃ e:ActualBinCodeword p R a i≃Q i,
      ∀ z q,4*h*(actualCodeSurvivors p R a i q z).card<p i q↔e z=q) ∧
    ∀ i∈small,∀ q v,
      codePrimeBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W) i q v⊆R := by
  have hsole (i:I) (hi:i∈small) (q:Q i):(res i q).card=1 := by
    obtain ⟨r,hr⟩:=every_small_prime_occurs w hw dummy i q (hOccurs i hi) ((hsmallExact i).mp hi)
    exact (hslots r _ hr).1
  have hnotNone (i:I) (hi:i∈small) (q:Q i):t' i q≠none := by
    intro h
    have he:=hsole i hi q
    rw [hEmpty i hi q h,Finset.card_empty] at he
    omega
  constructor
  · intro i hi
    rcases actual_bin_bijection p R a i (hs i) (hQ i)
      (fun q=>by rw [hc i hi q];omega) (hbig i) with h|h
    · exact False.elim (hnotNone i hi (dummy i) (hpriority i hi h (dummy i)))
    · exact h
  · intro i hi q v
    cases he:t' i q with
    | none => exact False.elim (hnotNone i hi q he)
    | some z =>
      have hres' := hres i hi q z he
      rw [hsole i hi q] at hres'
      have hs' : (actualCodeSurvivors p R a i q z.val).card=1 := by omega
      let B:=codePrimeBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W) i q
      have hB:∑ j,(B j).card=p i q-1:=by
        calc
          _ = ∑ j,c i q j:=Finset.sum_congr rfl (fun j _=>codePrimeBlock_card i q j)
          _ = _ :=hc i hi q
      have hforce:=code_budget_saturated R B (fun r j=>a r (.code i j))
        (fun r=>a r (.prime i q)) (fun j=>(z.val j).val)
        (hp i q) hB hs'
      exact hforce.1 v

end Erdos1189
