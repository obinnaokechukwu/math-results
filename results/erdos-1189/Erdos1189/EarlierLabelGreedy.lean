module
public import Erdos1189.PatternPrimeRosters
public import Erdos1189.SmallBinUniquePrime
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Fully fixed compatible tuples ending at j. A bin may have no
selected prime; otherwise its sole compatible prime is recorded in
choice. Earlier sole-reservation matching and large-code bijections
give exactly this one-prime-per-bin property. -/
noncomputable def compatibleLabelRows {I:Type*} [DecidableEq I]
    {Q:I → Type*} [∀ a,DecidableEq (Q a)]
    {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ}
    (T:Finset (ConstructionPattern Q w)) (choice:∀ a,Option (Q a)) (j:Fin b) :
    Finset (ConstructionPattern Q w) :=
  T.filter (fun r=>constructionLast r.1=j ∧ ∀ a:↥r.1.val,choice a.val=some (r.2.1 a))

/-- At most one actual tuple per label can contribute in the earlier
greedy test: the label determines its type/copy, and the selected
prime choice determines every tuple entry. -/
theorem compatibleLabelRows_card_le {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,DecidableEq (Q a)]
    {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ}
    (T:Finset (ConstructionPattern Q w)) (choice:∀ a,Option (Q a)) (j:Fin b) :
    (compatibleLabelRows T choice j).card≤constructionWstar w j := by
  let U:=compatibleLabelRows T choice j
  let f:↥U → ConstructionLabel w j:=fun r=>
    ⟨⟨r.val.1,(Finset.mem_filter.mp r.property).2.1⟩,r.val.2.2⟩
  have hi:Function.Injective f := by
    intro r r' he
    apply Subtype.ext
    have hr:∀ a:↥r.val.1.val,choice a.val=some (r.val.2.1 a):=
      (Finset.mem_filter.mp r.property).2.2
    have hr':∀ a:↥r'.val.1.val,choice a.val=some (r'.val.2.1 a):=
      (Finset.mem_filter.mp r'.property).2.2
    have ht:constructionPatternTag r.val=constructionPatternTag r'.val :=
      congrArg (fun z:ConstructionLabel w j=>(⟨z.1.val,z.2⟩:Σ A:ConstructionType large u x,Fin (w A))) he
    have hA:r.val.1=r'.val.1:=congrArg (fun z:(Σ A:ConstructionType large u x,Fin (w A))=>z.1) ht
    apply constructionPattern_tag_set_injective _ _ ht
    ext q
    constructor
    · intro hq
      obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hq
      let a':↥r'.val.1.val:=⟨a.val,by rw [←hA];exact a.property⟩
      have he' : r.val.2.1 a=r'.val.2.1 a':=
        Option.some.inj ((hr a).symm.trans (hr' a'))
      exact Finset.mem_image.mpr ⟨a',Finset.mem_attach _ _,by
        change Sigma.mk a.val (r'.val.2.1 a')=q
        rw [←he']
        exact ha⟩
    · intro hq
      obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hq
      let a':↥r.val.1.val:=⟨a.val,by rw [hA];exact a.property⟩
      have he' : r'.val.2.1 a=r.val.2.1 a':=
        Option.some.inj ((hr' a).symm.trans (hr a'))
      exact Finset.mem_image.mpr ⟨a',Finset.mem_attach _ _,by
        change Sigma.mk a.val (r.val.2.1 a')=q
        rw [←he']
        exact ha⟩
  have hh:=Fintype.card_le_of_injective f hi
  simpa only [Fintype.card_coe,U,constructionWstar] using hh

/-- The actual earlier test alphabet with its extra symbol has a
choice avoiding every compatible pattern label. If it has two spare
symbols then the remaining set has cardinal at least two, exactly
the later completion-of-control argument. -/
theorem earlier_label_available {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,DecidableEq (Q a)]
    {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {P:Type*} [DecidableEq P]
    (T:Finset (ConstructionPattern Q w)) (choice:∀ a,Option (Q a)) (j:Fin b)
    (A:Finset P) (symbol:ConstructionPattern Q w → P) (k:ℕ)
    (hA:constructionWstar w j+k≤A.card) :
    k≤(A\(compatibleLabelRows T choice j).image symbol).card := by
  have he:((compatibleLabelRows T choice j).image symbol).card≤constructionWstar w j:=
    Finset.card_image_le.trans (compatibleLabelRows_card_le T choice j)
  have hs:=Finset.le_card_sdiff ((compatibleLabelRows T choice j).image symbol) A
  omega

end Erdos1189
