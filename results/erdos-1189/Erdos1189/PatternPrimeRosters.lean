module
public import Erdos1189.ConstructionRoster
public import Erdos1189.PhysicalMomentCount
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Tauto

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Actual prime identity retains its bin and dependent prime index. -/
abbrev ConstructionPrime (I:Type*) (Q:I → Type*) := Σ a:I,Q a

noncomputable def patternPrimeSet {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} (r:ConstructionPattern Q w) :
    Finset (ConstructionPrime I Q) :=
  r.1.val.attach.image (fun a=>⟨a.val,r.2.1 a⟩)

noncomputable def constructionLargePrime {I:Type*} [DecidableEq I] {Q:I → Type*}
    {b:ℕ} (large:Fin b ↪ I) (q:ConstructionPrime I Q) : Prop :=
  ∃ j:Fin b,large j=q.1

noncomputable def patternSmallPrimeSet {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} (r:ConstructionPattern Q w) :
    Finset (ConstructionPrime I Q) :=
  (patternPrimeSet r).filter (fun q=>¬constructionLargePrime large q)

noncomputable def patternLargePrimeSet {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} (r:ConstructionPattern Q w) :
    Finset (ConstructionPrime I Q) :=
  (patternPrimeSet r).filter (constructionLargePrime large)

theorem patternPrimeSet_card {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} (r:ConstructionPattern Q w) :
    (patternPrimeSet r).card=r.1.val.card := by
  unfold patternPrimeSet
  rw [Finset.card_image_of_injOn,Finset.card_attach]
  intro a _ a' _ he
  exact Subtype.ext (congrArg Sigma.fst he)

theorem patternPrimeSet_split {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} (r:ConstructionPattern Q w) :
    patternPrimeSet r=patternSmallPrimeSet r∪patternLargePrimeSet r := by
  ext q
  simp only [patternSmallPrimeSet,patternLargePrimeSet,Finset.mem_filter,Finset.mem_union]
  tauto

/-- The type/copy tag, together with the actual prime tuple set,
determines the original labelled row uniquely. -/
def constructionPatternTag {I:Type*} [DecidableEq I] {Q:I → Type*}
    {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} (r:ConstructionPattern Q w) :
    (Σ A:ConstructionType large u x,Fin (w A)) :=
  ⟨r.1,r.2.2⟩

theorem constructionPattern_tag_set_injective {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} (r r':ConstructionPattern Q w)
    (ht:constructionPatternTag r=constructionPatternTag r')
    (hS:patternPrimeSet r=patternPrimeSet r') : r=r' := by
  obtain ⟨A,tuple,k⟩:=r
  obtain ⟨A',tuple',k'⟩:=r'
  have hA:A=A':=congrArg Sigma.fst ht
  subst A'
  have hk:k=k':=eq_of_heq (Sigma.mk.inj_iff.mp ht).2
  subst k'
  have htuple:tuple=tuple':=by
    funext a
    have hm:(⟨a.val,tuple a⟩:ConstructionPrime I Q)∈patternPrimeSet (⟨A,tuple,k⟩:ConstructionPattern Q w) :=
      Finset.mem_image.mpr ⟨a,Finset.mem_attach _ _,rfl⟩
    rw [hS] at hm
    obtain ⟨a',_,ha⟩:=Finset.mem_image.mp hm
    have hval:a'.val=a.val:=congrArg Sigma.fst ha
    have he:a'=a:=Subtype.ext hval
    subst a'
    exact (eq_of_heq (Sigma.mk.inj_iff.mp ha).2).symm
  subst tuple'
  rfl

/-- Canonical finite array of at most h prime slots, with genuine
unused positions padded by none. -/
noncomputable def paddedPrimeSlots {P:Type*} [DecidableEq P]
    (S:Finset P) (h:ℕ) (_hS:S.card≤h) (i:Fin h) : Option P :=
  if hi:i.val<S.card then
    some (((Fintype.equivFin (↥S)).symm ⟨i.val,by simpa using hi⟩).val)
  else none

theorem paddedPrimeSlots_iff {P:Type*} [DecidableEq P] (S:Finset P)
    (h:ℕ) (hS:S.card≤h) (q:P) :
    q∈S ↔ ∃ i:Fin h,paddedPrimeSlots S h hS i=some q := by
  constructor
  · intro hq
    let j:=Fintype.equivFin (↥S) ⟨q,hq⟩
    have hj:j.val<S.card:=by simpa using j.isLt
    refine ⟨⟨j.val,hj.trans_le hS⟩,?_⟩
    unfold paddedPrimeSlots
    rw [dite_eq_left hj]
    have he: (⟨j.val,by simpa using hj⟩:Fin (Fintype.card (↥S)))=j:=Fin.ext rfl
    rw [he,Equiv.symm_apply_apply]
  · rintro ⟨i,hi⟩
    unfold paddedPrimeSlots at hi
    split at hi
    · rename_i hlt
      have he:=Option.some.inj hi
      have hm:=((Fintype.equivFin (↥S)).symm ⟨i.val,by simpa using hlt⟩).property
      exact he ▸ hm
    · simp at hi

end Erdos1189
