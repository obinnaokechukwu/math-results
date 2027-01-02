module
public import Erdos1189.ActiveRootFreeEscape
public import Erdos1189.LargeAlphabetWeight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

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
local notation "Prime" => ConstructionPrime I Q

/-- Exactly the large coordinates fixed during test i: a genuinely
restricted prime, in a genuinely tested large bin j≤ i. -/
noncomputable def activeFixedPrimes (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (code:∀ j,ActualBinCodeword p R a j) (i:Fin b) : Finset Prime :=
  (allLargePrimes large).filter (fun q=>
    (∃ j:{j:Fin b // j≤ i},large j.val=q.1) ∧
      4*h*(actualCodeSurvivors p R a q.1 q.2 (code q.1)).card<p q.1 q.2)

omit [∀ a,DecidableEq (Q a)] in
theorem activeFixedPrimes_subset (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (code:∀ j,ActualBinCodeword p R a j) (i:Fin b) :
    activeFixedPrimes p R a code i⊆allLargePrimes large :=
  Finset.filter_subset _ _

omit [∀ a,DecidableEq (Q a)] in
/-- Count any actual restricted-prime roster with at most one prime
per original large bin. -/
theorem restricted_large_roster_card (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (code:∀ j,ActualBinCodeword p R a j)
    (T:Finset Prime) (hT:T⊆allLargePrimes large)
    (hr:∀ q∈T,4*h*(actualCodeSurvivors p R a q.1 q.2 (code q.1)).card<p q.1 q.2)
    (hunique:∀ i q q',4*h*(actualCodeSurvivors p R a i q (code i)).card<p i q →
      4*h*(actualCodeSurvivors p R a i q' (code i)).card<p i q' → q=q') :
    T.card≤b := by
  have hmap:T.image (fun q:Prime=>q.1)⊆Finset.univ.image large := by
    intro j hj
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hj
    obtain ⟨i,hi⟩:=(Finset.mem_filter.mp (hT hq)).2
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  have hi:Set.InjOn (fun q:Prime=>q.1) (↑T:Set Prime) := by
    intro q hq q' hq' he
    obtain ⟨i,r⟩:=q
    obtain ⟨i',r'⟩:=q'
    dsimp at he
    subst i'
    have he:=hunique i r r' (hr _ hq) (hr _ hq')
    subst r'
    rfl
  have hh:=Finset.card_le_card hmap
  rw [Finset.card_image_of_injOn hi,Finset.card_image_of_injective _ large.injective,
    Finset.card_univ,Fintype.card_fin] at hh
  exact hh

omit [∀ a,DecidableEq (Q a)] in
theorem activeFixedPrimes_card (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (code:∀ j,ActualBinCodeword p R a j) (i:Fin b)
    (hunique:∀ j q q',4*h*(actualCodeSurvivors p R a j q (code j)).card<p j q →
      4*h*(actualCodeSurvivors p R a j q' (code j)).card<p j q' → q=q') :
    (activeFixedPrimes p R a code i).card≤b :=
  restricted_large_roster_card p R a code _ (activeFixedPrimes_subset p R a code i)
    (fun _q hq=>(Finset.mem_filter.mp hq).2.2) hunique

omit [Fintype I] in
/-- At a tested unrestricted prime, at most D assigned symbols are
removed by the active switch. Since P≥8hD, the literal surviving
alphabet still has at least P/(8h) symbols. -/
theorem active_unrestricted_large_bound (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (code:∀ j,ActualBinCodeword p R a j) (i:Fin b) (y:Fin (t i)) (q:Prime)
    (hP:8*h*D≤p q.1 q.2)
    (hun:p q.1 q.2≤4*h*(actualCodeSurvivors p R a q.1 q.2 (code q.1)).card) :
    p q.1 q.2≤8*h*(availableAfterActive p R a code i y q).card := by
  by_cases htest:∃ j:{j:Fin b // j≤ i},large j.val=q.1
  · obtain ⟨j,hj⟩:=htest
    obtain ⟨a',r⟩:=q
    change large j.val=a' at hj
    subst a'
    rw [availableAfterActive_tested]
    change p (large j.val) r≤8*h*(activePrimeAlphabet p R a i j r (code (large j.val)) y).card
    have hge:=activePrimeAlphabet_card_ge p R a i j r (code (large j.val)) y
    have ha:(actualCodeSurvivors p R a (large j.val) r (code (large j.val))).card≤
        (activePrimeAlphabet p R a i j r (code (large j.val)) y).card+D:=by omega
    have hm:=Nat.mul_le_mul_left (4*h) ha
    rw [Nat.mul_add] at hm
    have h1: p (large j.val) r≤
        4*h*(activePrimeAlphabet p R a i j r (code (large j.val)) y).card+4*h*D := hun.trans hm
    have h2:8*h*(activePrimeAlphabet p R a i j r (code (large j.val)) y).card=
        2*(4*h*(activePrimeAlphabet p R a i j r (code (large j.val)) y).card):=by ring
    have h3:8*h*D=2*(4*h*D):=by ring
    change 8*h*D≤p (large j.val) r at hP
    rw [h3] at hP
    omega
  · rw [availableAfterActive_untested p R a code i y q (fun j hj=>htest ⟨j,hj⟩)]
    calc
      _ ≤ 4*h*(actualCodeSurvivors p R a q.1 q.2 (code q.1)).card := hun
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_right _ (by decide:4≤8)

/-- Actual nonemptiness of every large available alphabet; tested
primes have the spare W_j+indicator, untested ones retain D. -/
theorem active_large_available_nonempty (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (code:∀ j,ActualBinCodeword p R a j) (i:Fin b) (y:Fin (t i))
    (hD:0<D) (hW:∀ j,0<W j ∧ W j+1≤D)
    (hd:∀ q∈allLargePrimes large,D≤(actualCodeSurvivors p R a q.1 q.2 (code q.1)).card)
    (q:Prime) (hq:q∈allLargePrimes large) :
    (availableAfterActive p R a code i y q).Nonempty := by
  apply Finset.card_pos.mp
  by_cases ht:∃ j:{j:Fin b // j≤ i},large j.val=q.1
  · obtain ⟨j,hj⟩:=ht
    obtain ⟨a',r⟩:=q
    change large j.val=a' at hj
    subst a'
    rw [availableAfterActive_tested]
    have he:=activePrimeAlphabet_spare p R a i j r (code (large j.val)) y (hd _ hq) (hW j.val).2
    exact (hW j.val).1.trans_le ((Nat.le_add_right _ _).trans he)
  · rw [availableAfterActive_untested p R a code i y q (fun j hj=>ht ⟨j,hj⟩)]
    exact hD.trans_le (hd q hq)

end Active
end Erdos1189
