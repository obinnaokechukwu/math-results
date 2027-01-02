module
public import Erdos1189.PatternSupportIdentity

@[expose] public section
namespace Erdos1189

variable {I:Type*} [DecidableEq I] {Q:I→Type*}
  [∀ a,DecidableEq (Q a)] {b h:ℕ} {large:Fin b ↪ I} {u:I→ℕ} {x:ℕ}

inductive ConstructionSupportKey {I:Type*} [DecidableEq I] (Q:I→Type*)
    {b:ℕ} (large:Fin b ↪ I) (u:I→ℕ) (x h:ℕ) where
  | pattern (A:ConstructionType large u x) (f:ConstructionTuple Q A)
  | root
  | code (a:I) (v:Fin h)
  | rootSwitch (i:Fin b)
  | codePrime (a:I) (q:Q a) (v:Fin h)
  | switchPrime (i:Fin b) (j:{j:Fin b // j≤i}) (q:Q (large j.val))

def constructionKeySupport :
    ConstructionSupportKey Q large u x h→Finset (ConstructionCoordinate I Q h b)
  | .pattern A f=>patternKeySupport ⟨A,f⟩
  | .root=>{.root}
  | .code a v=>{.code a v}
  | .rootSwitch i=>{.root,.switch i}
  | .codePrime a q v=>{.code a v,.prime a q}
  | .switchPrime i j q=>{.switch i,.prime (large j.val) q}

def constructionCoordinateKind : ConstructionCoordinate I Q h b→ℕ
  | .root=>0
  | .code _ _=>1
  | .switch _=>2
  | .prime _ _=>3

def constructionKeyKinds : ConstructionSupportKey Q large u x h→Finset ℕ
  | .pattern _ _=>{3}
  | .root=>{0}
  | .code _ _=>{1}
  | .rootSwitch _=>{0,2}
  | .codePrime _ _ _=>{1,3}
  | .switchPrime _ _ _=>{2,3}

theorem constructionKeySupport_kinds (K:ConstructionSupportKey Q large u x h) :
    (constructionKeySupport K).image constructionCoordinateKind=constructionKeyKinds K := by
  cases K with
  | pattern A f =>
    ext n
    constructor
    · intro hn
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hn
      obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hq
      exact Finset.mem_singleton_self 3
    · intro hn
      have he:n=3:=Finset.mem_singleton.mp hn
      subst n
      let a:↥A.val:=⟨large (constructionLast A),constructionLast_mem A⟩
      exact Finset.mem_image.mpr ⟨ConstructionCoordinate.prime a.val (f a),
        Finset.mem_image.mpr ⟨a,Finset.mem_attach _ _,rfl⟩,rfl⟩
  | root => simp [constructionKeySupport,constructionKeyKinds,constructionCoordinateKind]
  | code => simp [constructionKeySupport,constructionKeyKinds,constructionCoordinateKind]
  | rootSwitch => simp [constructionKeySupport,constructionKeyKinds,constructionCoordinateKind]
  | codePrime => simp [constructionKeySupport,constructionKeyKinds,constructionCoordinateKind]
  | switchPrime => simp [constructionKeySupport,constructionKeyKinds,constructionCoordinateKind]

/-- A support determines its exact original row-group key. Distinct
kinds are separated by their literal coordinate kinds; within each
kind constructor equality recovers every original index. -/
theorem constructionKeySupport_injective :
    Function.Injective (constructionKeySupport (Q:=Q) (large:=large) (u:=u) (x:=x) (h:=h)) := by
  classical
  intro K L he
  have hKind:=congrArg (fun S=>S.image constructionCoordinateKind) he
  rw [constructionKeySupport_kinds,constructionKeySupport_kinds] at hKind
  cases K <;> cases L <;> simp only [constructionKeyKinds] at hKind
  all_goals try exact False.elim ((by decide : _≠_) hKind)
  · rename_i A f B g
    have hkey:(⟨A,f⟩:ConstructionPatternKey Q)=⟨B,g⟩:=patternKeySupport_injective he
    cases hkey
    rfl
  · rfl
  · rename_i a v a' v'
    have hcod:ConstructionCoordinate.code (Q:=Q) (b:=b) a v=
        ConstructionCoordinate.code a' v':=Finset.singleton_injective he
    cases hcod
    rfl
  · rename_i i i'
    have hm:ConstructionCoordinate.switch (I:=I) (Q:=Q) (h:=h) i∈
        ({.root,.switch i'}:Finset (ConstructionCoordinate I Q h b)):=by
      change ConstructionCoordinate.switch i∈constructionKeySupport (large:=large) (u:=u) (x:=x) (.rootSwitch i')
      rw [←he];simp [constructionKeySupport]
    have hh:ConstructionCoordinate.switch (I:=I) (Q:=Q) (h:=h) i=
        ConstructionCoordinate.switch i':=Finset.mem_singleton.mp
      ((Finset.mem_insert.mp hm).resolve_left (by intro hc;cases hc))
    cases hh
    rfl
  · rename_i a q v a' q' v'
    have hm:ConstructionCoordinate.code (Q:=Q) (b:=b) a v∈
        ({.code a' v',.prime a' q'}:Finset (ConstructionCoordinate I Q h b)):=by
      change ConstructionCoordinate.code a v∈constructionKeySupport (large:=large) (u:=u) (x:=x) (.codePrime a' q' v')
      rw [←he];simp [constructionKeySupport]
    have hh:ConstructionCoordinate.code (Q:=Q) (b:=b) a v=
        ConstructionCoordinate.code a' v':=(Finset.mem_insert.mp hm).resolve_right
      (by intro hp; have h:=Finset.mem_singleton.mp hp; cases h)
    cases hh
    have hm':ConstructionCoordinate.prime (h:=h) (b:=b) a q∈
        ({.code a v,.prime a q'}:Finset (ConstructionCoordinate I Q h b)):=by
      change ConstructionCoordinate.prime a q∈constructionKeySupport (large:=large) (u:=u) (x:=x) (.codePrime a q' v)
      rw [←he];simp [constructionKeySupport]
    have hh':ConstructionCoordinate.prime (h:=h) (b:=b) a q=
        ConstructionCoordinate.prime a q':=Finset.mem_singleton.mp
      ((Finset.mem_insert.mp hm').resolve_left (by intro hc;cases hc))
    cases hh'
    rfl
  · rename_i i j q i' j' q'
    have hm:ConstructionCoordinate.switch (I:=I) (Q:=Q) (h:=h) i∈
        ({.switch i',.prime (large j'.val) q'}:Finset (ConstructionCoordinate I Q h b)):=by
      change ConstructionCoordinate.switch i∈constructionKeySupport (large:=large) (u:=u) (x:=x) (.switchPrime i' j' q')
      rw [←he];simp [constructionKeySupport]
    have hh:ConstructionCoordinate.switch (I:=I) (Q:=Q) (h:=h) i=
        ConstructionCoordinate.switch i':=(Finset.mem_insert.mp hm).resolve_right
      (by intro hp;have h:=Finset.mem_singleton.mp hp;cases h)
    cases hh
    have hm':ConstructionCoordinate.prime (h:=h) (b:=b) (large j.val) q∈
        ({.switch i,.prime (large j'.val) q'}:Finset (ConstructionCoordinate I Q h b)):=by
      change ConstructionCoordinate.prime (large j.val) q∈constructionKeySupport (large:=large) (u:=u) (x:=x) (.switchPrime i j' q')
      rw [←he];simp [constructionKeySupport]
    have hh':ConstructionCoordinate.prime (h:=h) (b:=b) (large j.val) q=
        ConstructionCoordinate.prime (large j'.val) q':=Finset.mem_singleton.mp
      ((Finset.mem_insert.mp hm').resolve_left (by intro hc;cases hc))
    have hj:j=j':=Subtype.ext (large.injective (by injection hh'))
    subst j'
    have hq:q=q':=by injection hh'
    subst q'
    rfl

end Erdos1189
