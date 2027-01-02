module
public import Erdos1189.ConstructionRoster
public import Erdos1189.CodePhysical
public import Erdos1189.SwitchActivation

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- Physical row identities of each block, as an embedding of the exact
copy index. The block roster is independent of any reassignment. -/
def constructionBlock {R:Type*} {n:ℕ} (e:Fin n ↪ R) : Finset R :=
  Finset.univ.map e

theorem constructionBlock_card {R:Type*} {n:ℕ} (e:Fin n ↪ R) :
    (constructionBlock e).card=n := by simp [constructionBlock]

theorem constructionBlock_mem {R:Type*} {n:ℕ} (e:Fin n ↪ R) (r:R) :
    r∈constructionBlock e ↔ ∃ k,e k=r := by simp [constructionBlock]

section Blocks
variable {I:Type*} [DecidableEq I] {Q:I → Type*} [∀ a,DecidableEq (Q a)]
variable {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
variable {w:ConstructionType large u x → ℕ} {root:ℕ}
variable {s:I → Fin h → ℕ} {t:Fin b → ℕ} {l:I → ℕ}
variable {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}

local notation "Row" => ConstructionRow w root s t l D c W
local notation "Coord" => ConstructionCoordinate I Q h b

noncomputable def rootBlock : Finset Row := by
  classical
  exact constructionBlock ⟨fun k=>.inr (.inl k),by intro k k' hk;exact Sum.inl.inj (Sum.inr.inj hk)⟩

noncomputable def codeUnaryBlock (a:I) (v:Fin h) : Finset Row := by
  classical
  exact constructionBlock ⟨fun k=>.inr (.inr (.inl ⟨a,v,k⟩)),by
    intro k k' hk
    simp only [Sum.inr.inj_iff,Sum.inl.inj_iff,Sigma.mk.inj_iff,heq_eq_eq,true_and] at hk
    exact hk⟩

noncomputable def rootSwitchBlock (i:Fin b) : Finset Row := by
  classical
  exact constructionBlock ⟨fun k=>.inr (.inr (.inr (.inl ⟨i,k⟩))),by
    intro k k' hk
    simp only [Sum.inr.inj_iff,Sum.inl.inj_iff,Sigma.mk.inj_iff,heq_eq_eq,true_and] at hk
    exact hk⟩

noncomputable def codePrimeBlock (a:I) (q:Q a) (v:Fin h) : Finset Row := by
  classical
  exact constructionBlock ⟨fun k=>.inr (.inr (.inr (.inr (.inl ⟨a,q,v,k⟩)))),by
    intro k k' hk
    simp only [Sum.inr.inj_iff,Sum.inl.inj_iff,Sigma.mk.inj_iff,heq_eq_eq,true_and] at hk
    exact hk⟩

noncomputable def switchPrimeBlock (i:Fin b) (j:{j:Fin b // j≤i})
    (q:Q (large j.val)) : Finset Row := by
  classical
  exact constructionBlock ⟨fun k=>.inr (.inr (.inr (.inr (.inr ⟨i,j,q,k⟩)))),by
    intro k k' hk
    simp only [Sum.inr.inj_iff,Sigma.mk.inj_iff,heq_eq_eq,true_and] at hk
    exact hk⟩

omit [∀ a,DecidableEq (Q a)] in
theorem rootBlock_card :
    (rootBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)).card=root-b := by
  unfold rootBlock
  exact constructionBlock_card _

omit [∀ a,DecidableEq (Q a)] in
theorem codeUnaryBlock_card (a:I) (v:Fin h) :
    (codeUnaryBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W) a v).card=s a v-l a := by
  unfold codeUnaryBlock
  exact constructionBlock_card _

omit [∀ a,DecidableEq (Q a)] in
theorem rootSwitchBlock_card (i:Fin b) :
    (rootSwitchBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W) i).card=t i-1 := by
  unfold rootSwitchBlock
  exact constructionBlock_card _

omit [∀ a,DecidableEq (Q a)] in
theorem codePrimeBlock_card (a:I) (q:Q a) (v:Fin h) :
    (codePrimeBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W) a q v).card=c a q v := by
  unfold codePrimeBlock
  exact constructionBlock_card _

omit [∀ a,DecidableEq (Q a)] in
theorem switchPrimeBlock_card (i:Fin b) (j:{j:Fin b // j≤i}) (q:Q (large j.val)) :
    (switchPrimeBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W) i j q).card=
      D-W j.val-(if j.val<i then 1 else 0) := by
  unfold switchPrimeBlock
  exact constructionBlock_card _

theorem rootBlock_support (r:Row)
    (hr:r∈rootBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)) :
    constructionRowSupport r=({.root}:Finset Coord) := by
  obtain ⟨k,hk⟩:= (constructionBlock_mem _ _).mp hr
  subst r
  rfl

theorem codeUnaryBlock_support (a:I) (v:Fin h) (r:Row)
    (hr:r∈codeUnaryBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W) a v) :
    constructionRowSupport r=({.code a v}:Finset Coord) := by
  obtain ⟨k,hk⟩:= (constructionBlock_mem _ _).mp hr
  subst r
  rfl

theorem rootSwitchBlock_support (i:Fin b) (r:Row)
    (hr:r∈rootSwitchBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W) i) :
    constructionRowSupport r=({.root,.switch i}:Finset Coord) := by
  obtain ⟨k,hk⟩:= (constructionBlock_mem _ _).mp hr
  subst r
  rfl

theorem codePrimeBlock_support (a:I) (q:Q a) (v:Fin h) (r:Row)
    (hr:r∈codePrimeBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W) a q v) :
    constructionRowSupport r=({.code a v,.prime a q}:Finset Coord) := by
  obtain ⟨k,hk⟩:= (constructionBlock_mem _ _).mp hr
  subst r
  rfl

theorem switchPrimeBlock_support (i:Fin b) (j:{j:Fin b // j≤i}) (q:Q (large j.val)) (r:Row)
    (hr:r∈switchPrimeBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W) i j q) :
    constructionRowSupport r=({.switch i,.prime (large j.val) q}:Finset Coord) := by
  obtain ⟨k,hk⟩:= (constructionBlock_mem _ _).mp hr
  subst r
  rfl

end Blocks
end Erdos1189
