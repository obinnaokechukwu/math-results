module
public import Erdos1189.ControlBlocks
public import Erdos1189.SmallBinSampling
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

section Reassign
variable {I:Type*} [DecidableEq I] {Q:I → Type*} [∀ a,DecidableEq (Q a)]
variable {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
variable {w:ConstructionType large u x → ℕ} {root:ℕ}
variable {s:I → Fin h → ℕ} {t:Fin b → ℕ} {l:I → ℕ}
variable {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
local notation "Row" => ConstructionRow w root s t l D c W
local notation "BlockRoot" => rootBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)
local notation "BlockCode" => codeUnaryBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)
local notation "BlockSwitch" => rootSwitchBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)
local notation "BlockPrime" => codePrimeBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)

noncomputable def actualRootSurvivors (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p)) : Finset (Fin root) :=
  Finset.univ\((R∩BlockRoot).image (fun r=>a r .root))

omit [∀ A,DecidableEq (Q A)] in
theorem actualRootSurvivors_card_ge (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p)) (hb:b≤root):
    b≤(actualRootSurvivors p R a).card := by
  have he:((R∩BlockRoot).image (fun r=>a r .root)).card≤root-b:=
    Finset.card_image_le.trans ((Finset.card_le_card Finset.inter_subset_right).trans
      (le_of_eq (rootBlock_card (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W))))
  have hf:(actualRootSurvivors p R a).card+((R∩BlockRoot).image (fun r=>a r .root)).card=root := by
    unfold actualRootSurvivors
    let B:Finset (Fin root):=(R∩BlockRoot).image (fun r=>a r .root)
    change ((Finset.univ:Finset (Fin root))\B).card+B.card=root
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  omega

/-- Actual surviving codeword roster of bin A under arbitrary
reassignment of every retained row. -/
abbrev ActualBinCodeword (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p)) (A:I) :=
  SurvivingCodeword R (BlockCode A) (fun r v=>a r (.code A v))

noncomputable def actualCodeSurvivors (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p)) (A:I) (q:Q A)
    (z:ActualBinCodeword p R a A) : Finset (Fin (p A q)) :=
  codeSurvivors R (BlockPrime A q) (fun r v=>a r (.code A v))
    (fun r=>a r (.prime A q)) (fun v=>(z v).val)

omit [∀ A,DecidableEq (Q A)] in
/-- The actual bin bijection alternative, directly from the exact row
budget of its physical unary and code-prime row blocks. -/
theorem actual_bin_bijection [∀ A,Fintype (Q A)]
    (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p)) (A:I)
    (hs:∀ v,l A≤s A v) (hQ:Fintype.card (Q A)=(l A)^h)
    (hc:∀ q:Q A,(∑ v,c A q v)≤p A q)
    (hbig:∀ q:Q A,∀ v,2*p A q<4*h*c A q v) :
    (∃ z:ActualBinCodeword p R a A,∀ q:Q A,¬(4*h*(actualCodeSurvivors p R a A q z).card<p A q)) ∨
    ∃ e:ActualBinCodeword p R a A≃Q A,
      ∀ z q,(4*h*(actualCodeSurvivors p R a A q z).card<p A q)↔e z=q := by
  exact survivingCodeword_bijection R (BlockCode A) (fun r v=>a r (.code A v))
    (p A) (BlockPrime A) (fun q r=>a r (.prime A q)) (c A) (l A)
    hs (fun v=>le_of_eq (codeUnaryBlock_card A v)) hQ
    (fun q v=>le_of_eq (codePrimeBlock_card A q v)) hc hbig

omit [∀ A,DecidableEq (Q A)] in
/-- Exact positive surviving alphabet in a small bin: the physical
code-prime control blocks have only p−1 row identities in total. -/
theorem actual_code_survivors_pos (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p)) (A:I) (q:Q A)
    (z:ActualBinCodeword p R a A) (hc:(∑ v,c A q v)<p A q) :
    0<(actualCodeSurvivors p R a A q z).card := by
  let B:=BlockPrime A q
  let av:=fun (r:Row) (v:Fin h)=>a r (.code A v)
  let aq:=fun r:Row=>a r (.prime A q)
  let zv:=fun v:Fin h=>(z v).val
  have he: (codeExcluded R B av aq zv).card≤∑ v,c A q v:=
    (codeExcluded_card_le R B av aq zv).trans (Finset.sum_le_sum (fun v _=>
      (Finset.card_le_card (codeApplicable_subset R B av zv v)).trans
        (le_of_eq (codePrimeBlock_card A q v))))
  have hsum:=codeSurvivors_card_add R B av aq zv
  change (codeSurvivors R B av aq zv).card+(codeExcluded R B av aq zv).card=p A q at hsum
  change 0<(codeSurvivors R B av aq zv).card
  omega

noncomputable def actualSwitchSurvivors (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p)) (i:Fin b) (z:Fin root) :
    Finset (Fin (t i)) :=
  switchSurvivors R (BlockSwitch i) (fun r=>a r .root) (fun r=>a r (.switch i)) z

omit [∀ A,DecidableEq (Q A)] in
/-- The root/switch relation is a genuine bijection once the partial
escape argument shows every root value needs an active switch. -/
theorem actual_switch_bijection (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p)) (hb:b≤root) (ht:∀ i,0<t i)
    (hlive:∀ z:↥(actualRootSurvivors p R a),∃ i,2*(actualSwitchSurvivors p R a i z.val).card<t i) :
    ∃ e:↥(actualRootSurvivors p R a)≃Fin b,
      ∀ z i,2*(actualSwitchSurvivors p R a i z.val).card<t i ↔ e z=i := by
  refine switchActivation_bijection (actualRootSurvivors p R a) R BlockSwitch t
    (fun r=>a r .root) (fun i r=>a r (.switch i)) ?_ ?_ hlive
  · intro i
    rw [rootSwitchBlock_card]
    have hi:=ht i
    omega
  · simpa only [Fintype.card_fin] using actualRootSurvivors_card_ge p R a hb

end Reassign
end Erdos1189
