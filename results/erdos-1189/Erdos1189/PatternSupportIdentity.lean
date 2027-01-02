module
public import Erdos1189.ConstructionRoster
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace Erdos1189

variable {I:Type*} [DecidableEq I] {Q:I→Type*}
  [∀ a,DecidableEq (Q a)] {b h:ℕ} {large:Fin b ↪ I} {u:I→ℕ} {x:ℕ}

abbrev ConstructionPatternKey (Q:I→Type*) :=
  Σ A:ConstructionType large u x,ConstructionTuple Q A

def patternKeySupport (k:ConstructionPatternKey (large:=large) (u:=u) (x:=x) Q) :
    Finset (ConstructionCoordinate I Q h b) :=
  k.1.val.attach.image (fun a=>.prime a.val (k.2 a))

/-- A physical pattern support recovers the original type and the
entire actual tuple; only the copy/multiplier label was forgotten. -/
theorem patternKeySupport_injective :
    Function.Injective (patternKeySupport (h:=h) (Q:=Q) (large:=large) (u:=u) (x:=x)) := by
  classical
  intro k l he
  rcases k with ⟨A,f⟩
  rcases l with ⟨B,g⟩
  have hAB:A=B:=by
    apply Subtype.ext
    ext a
    constructor
    · intro ha
      let aa:↥A.val:=⟨a,ha⟩
      have hm:ConstructionCoordinate.prime (h:=h) (b:=b) a (f aa)∈
          patternKeySupport ⟨A,f⟩:=Finset.mem_image.mpr ⟨aa,Finset.mem_attach _ _,rfl⟩
      rw [he] at hm
      obtain ⟨bb,_,hh⟩:=Finset.mem_image.mp hm
      have hval:bb.val=a:=by injection hh
      exact hval ▸ bb.property
    · intro ha
      let aa:↥B.val:=⟨a,ha⟩
      have hm:ConstructionCoordinate.prime (h:=h) (b:=b) a (g aa)∈
          patternKeySupport ⟨B,g⟩:=Finset.mem_image.mpr ⟨aa,Finset.mem_attach _ _,rfl⟩
      rw [←he] at hm
      obtain ⟨bb,_,hh⟩:=Finset.mem_image.mp hm
      have hval:bb.val=a:=by injection hh
      exact hval ▸ bb.property
  subst B
  have hfg:f=g:=by
    funext a
    have hm:ConstructionCoordinate.prime (h:=h) (b:=b) a.val (f a)∈
        patternKeySupport ⟨A,f⟩:=Finset.mem_image.mpr ⟨a,Finset.mem_attach _ _,rfl⟩
    rw [he] at hm
    obtain ⟨bb,_,hh⟩:=Finset.mem_image.mp hm
    have hb:bb=a:=Subtype.ext (by injection hh)
    subst bb
    have heq:g a=f a:=by injection hh
    exact heq.symm
  subst g
  rfl

theorem constructionPatternSupport_key {w:ConstructionType large u x→ℕ}
    (r:ConstructionPattern Q w) :
    constructionPatternSupport (h:=h) r=patternKeySupport ⟨r.1,r.2.1⟩ := rfl

/-- Exact fiber over one literal pattern support: its only varying
coordinate is the recorded copy number Fin(w A). -/
noncomputable def patternSupportFiberEquiv
    {w:ConstructionType large u x→ℕ} (A:ConstructionType large u x)
    (f:ConstructionTuple Q A) :
    {r:ConstructionPattern Q w // constructionPatternSupport (h:=h) r=patternKeySupport ⟨A,f⟩}
      ≃ Fin (w A) where
  toFun r:=Fin.cast (congrArg w (congrArg Sigma.fst
    (patternKeySupport_injective (h:=h) (show
      patternKeySupport (h:=h) ⟨r.val.1,r.val.2.1⟩=patternKeySupport (h:=h) ⟨A,f⟩ from r.property)))) r.val.2.2
  invFun k:=⟨⟨A,f,k⟩,rfl⟩
  left_inv r:=by
    rcases r with ⟨⟨B,g,k⟩,hr⟩
    have he: (⟨B,g⟩:ConstructionPatternKey Q)=⟨A,f⟩:=patternKeySupport_injective (h:=h)
      (show patternKeySupport (h:=h) ⟨B,g⟩=patternKeySupport (h:=h) ⟨A,f⟩ from hr)
    have hBA:B=A:=congrArg Sigma.fst he
    subst B
    have hgf:g=f:=by injection he
    subst g
    rfl
  right_inv k:=rfl

end Erdos1189
