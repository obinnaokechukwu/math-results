module
public import Erdos1189.ControlReassignment
public import Mathlib.Data.Fintype.BigOperators
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

private theorem switchExcluded_card_le_physical {R:Type*} [DecidableEq R] {S T:ℕ}
    (A B:Finset R) (a:R → Fin S) (b:R → Fin T) (y:Fin S) :
    (switchExcluded A B a b y).card≤B.card :=
  Finset.card_image_le.trans (Finset.card_le_card (fun _r hr=>
    (Finset.mem_inter.mp (Finset.mem_filter.mp hr).1).2))

open scoped Classical

section Actual
variable {I:Type*} [DecidableEq I] {Q:I → Type*} [∀ a,DecidableEq (Q a)]
variable {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
variable {w:ConstructionType large u x → ℕ} {root:ℕ}
variable {s:I → Fin h → ℕ} {t:Fin b → ℕ} {l:I → ℕ}
variable {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
local notation "Row" => ConstructionRow w root s t l D c W
local notation "Block" => switchPrimeBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)

/-- After the active test's switch symbol is fixed, use exactly those
code-surviving prime symbols not excluded by retained switch rows
applicable at that switch value. -/
noncomputable def activePrimeAlphabet (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p)) (i:Fin b)
    (j:{j:Fin b // j≤i}) (q:Q (large j.val))
    (z:ActualBinCodeword p R a (large j.val)) (y:Fin (t i)) :
    Finset (Fin (p (large j.val) q)) :=
  actualCodeSurvivors p R a (large j.val) q z \
    switchExcluded R (Block i j q) (fun r=>a r (.switch i))
      (fun r=>a r (.prime (large j.val) q)) y

omit [∀ a,DecidableEq (Q a)] in
/-- At most the actual switch-prime block multiplicity is spent,
regardless of reassignments or repeated effective exclusions. -/
theorem activePrimeAlphabet_card_ge (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p)) (i:Fin b)
    (j:{j:Fin b // j≤i}) (q:Q (large j.val))
    (z:ActualBinCodeword p R a (large j.val)) (y:Fin (t i)) :
    (actualCodeSurvivors p R a (large j.val) q z).card-
      (D-W j.val-(if j.val<i then 1 else 0))≤
        (activePrimeAlphabet p R a i j q z y).card := by
  let B:=Block i j q
  let X:=switchExcluded R B (fun r=>a r (.switch i))
    (fun r=>a r (.prime (large j.val) q)) y
  have hx:X.card≤B.card := switchExcluded_card_le_physical R B _ _ y
  have hB:B.card=D-W j.val-(if j.val<i then 1 else 0):=switchPrimeBlock_card i j q
  have hh:=Finset.le_card_sdiff X (actualCodeSurvivors p R a (large j.val) q z)
  change _≤(actualCodeSurvivors p R a (large j.val) q z\X).card
  exact (Nat.sub_le_sub_left (hx.trans (le_of_eq hB)) _).trans hh

omit [∀ a,DecidableEq (Q a)] in
theorem activePrimeAlphabet_spare (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p)) (i:Fin b)
    (j:{j:Fin b // j≤i}) (q:Q (large j.val))
    (z:ActualBinCodeword p R a (large j.val)) (y:Fin (t i))
    (hD:D≤(actualCodeSurvivors p R a (large j.val) q z).card)
    (hW:W j.val+1≤D) :
    W j.val+(if j.val<i then 1 else 0)≤(activePrimeAlphabet p R a i j q z y).card := by
  have hge:=activePrimeAlphabet_card_ge p R a i j q z y
  by_cases hj:j.val<i
  · simp only [hj,ite_true] at hge ⊢
    omega
  · simp only [hj,ite_false] at hge ⊢
    omega

/-- Genuine union of every physical switch-prime row incident to i.
The inactive switch can avoid all their switch symbols at once. -/
noncomputable def allSwitchPrimeRows [∀ a,Fintype (Q a)] (i:Fin b) : Finset Row :=
  (Finset.univ:Finset {j:Fin b // j≤i}).biUnion (fun j=>
    (Finset.univ:Finset (Q (large j.val))).biUnion (fun q=>Block i j q))

omit [∀ a,DecidableEq (Q a)] in
theorem allSwitchPrimeRows_card [∀ a,Fintype (Q a)] (i:Fin b) :
    (allSwitchPrimeRows (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W) i).card≤
      ∑ j:{j:Fin b // j≤i},(∑ _q:Q (large j.val),(D-W j.val-(if j.val<i then 1 else 0))) := by
  unfold allSwitchPrimeRows
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro j _
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun q _=>le_of_eq (switchPrimeBlock_card i j q)))

omit [∀ a,DecidableEq (Q a)] in
/-- At an inactive switch the physical root survivors have at least
half the alphabet, whereas the union of all its switch-prime rows
costs less than half. Therefore some actual switch symbol avoids every
one of those rows regardless of the selected large-prime word. -/
theorem inactiveSwitch_choice [∀ a,Fintype (Q a)]
    (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p)) (i:Fin b) (z:Fin root)
    (hinactive:t i≤2*(actualSwitchSurvivors p R a i z).card)
    (hcost:2*(∑ j:{j:Fin b // j≤i},(∑ _q:Q (large j.val),(D-W j.val-(if j.val<i then 1 else 0))))<t i) :
    ∃ y∈actualSwitchSurvivors p R a i z,
      ∀ r∈R∩allSwitchPrimeRows i,y≠a r (.switch i) := by
  let T:=allSwitchPrimeRows (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W) i
  let X:Finset (Fin (t i)):=(R∩T).image (fun r=>a r (.switch i))
  have hx:X.card≤T.card:=Finset.card_image_le.trans (Finset.card_le_card Finset.inter_subset_right)
  have ht:=allSwitchPrimeRows_card (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W) i
  change T.card≤_ at ht
  have hsub:=Finset.le_card_sdiff X (actualSwitchSurvivors p R a i z)
  have hpos:0<(actualSwitchSurvivors p R a i z\X).card:=by omega
  obtain ⟨y,hy⟩:=Finset.card_pos.mp hpos
  refine ⟨y,(Finset.mem_sdiff.mp hy).1,?_⟩
  intro r hr he
  exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_image.mpr ⟨r,hr,he.symm⟩)

end Actual
end Erdos1189
