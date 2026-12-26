module
public import WindowTexOriginalHierarchyPhysicalOriginTrackedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Actual finite return bank: seek the one preserved origin
tag on the correct side, clear it on its actual visit, and
stop. All Γ glyphs are physically echoed. -/
def texHierarchyPhysicalOriginReturnTableMaterial {p : Nat} {Γ : Type} (output : Fin p):
    TexHierarchyOrdinaryTableMaterial p (Bool⊕Unit) (Γ×Bool):=
  fun q xs=>match q with
  | .inr _=>⟨q,xs,fun _=>.stay⟩
  | .inl side=>
    if (xs output).2 then
      ⟨.inr (),fun i=>if i=output then ((xs i).1,false) else xs i,fun _=>.stay⟩
    else
      ⟨q,xs,fun i=>if i=output then if side then .left else .right else .stay⟩

theorem texHierarchyPhysicalOriginReturnMaterial {p : Nat} {Γ : Type}
    (output : Fin p) (home : Int) (n : Nat) (side : Bool)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Bool⊕Unit) (Γ×Bool))
    (entry : c.state=.inl side)
    (head : c.heads output=if side then home+Int.ofNat n else home-Int.ofNat n)
    (tag : ∀ z,(c.tape (output,z)).2=decide (z=home)):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalOriginReturnTableMaterial output))
      (n+1) c
    out.state=.inr () ∧
    (∀ i,out.heads i=if i=output then home else c.heads i) ∧
    (∀ i z,out.tape (i,z)=if i=output∧z=home then ((c.tape (i,z)).1,false) else c.tape (i,z)) ∧
    (∀ t<n+1,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalOriginReturnTableMaterial output)) t c).state≠.inr ()):=by
  let T:=texHierarchyPhysicalOriginReturnTableMaterial (Γ:=Γ) output
  induction n generalizing c with
  | zero=>
    have atHome : c.heads output=home:=by cases side <;> simpa using head
    have found : (c.tape (output,c.heads output)).2=true:=by rw [tag,atHome];simp
    have row : T c.state (texHierarchyOrdinaryScanMaterial c)=
        ⟨.inr (),fun i=>if i=output then ((c.tape (i,c.heads i)).1,false) else c.tape (i,c.heads i),fun _=>.stay⟩:=by
      unfold T texHierarchyPhysicalOriginReturnTableMaterial
      rw [entry]
      simp [texHierarchyOrdinaryScanMaterial,found]
    have step : texHierarchyOrdinaryStepMaterial T c=
        ⟨.inr (),c.heads,fun z=>if z.1=output∧z.2=home then ((c.tape z).1,false) else c.tape z⟩:=by
      unfold texHierarchyOrdinaryStepMaterial
      rw [row]
      apply texHierarchyOrdinaryConfigurationExtMaterial
      · rfl
      · funext i;exact Int.add_zero _
      · funext z
        rcases z with ⟨i,z⟩
        change (if z=c.heads i then if i=output then ((c.tape (i,c.heads i)).1,false) else c.tape (i,c.heads i) else c.tape (i,z))=_
        by_cases atOut : i=output
        · subst i
          rw [atHome]
          by_cases atTag : z=home <;> simp [atTag]
        · by_cases here : z=c.heads i <;> simp [here,atOut]
    intro out
    have actual : out=texHierarchyOrdinaryStepMaterial T c:=rfl
    rw [actual,step]
    refine ⟨rfl,?_,fun _ _=>rfl,?_⟩
    · intro i
      by_cases eq : i=output
      · subst i;rw [ite_eq_left rfl];exact atHome
      · rw [ite_eq_right eq]
    · intro t ht
      have eq : t=0:=by omega
      subst t
      rw [show (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) 0 c).state=c.state from rfl,entry]
      exact Sum.inl_ne_inr
  | succ n ih=>
    have notHome : c.heads output≠home:=by
      intro eq
      rw [eq] at head
      have pos : 0<Int.ofNat (n+1):=Int.ofNat_lt.mpr (Nat.zero_lt_succ n)
      cases side <;> simp at head <;> omega
    have notTag : (c.tape (output,c.heads output)).2=false:=by rw [tag];simp [notHome]
    let move : Motion:=if side then .left else .right
    have row : T c.state (texHierarchyOrdinaryScanMaterial c)=
        ⟨c.state,texHierarchyOrdinaryScanMaterial c,fun i=>if i=output then move else .stay⟩:=by
      unfold T texHierarchyPhysicalOriginReturnTableMaterial
      rw [entry]
      simp [texHierarchyOrdinaryScanMaterial,notTag,move]
    let next:=texHierarchyOrdinaryStepMaterial T c
    have actual : next=⟨c.state,fun i=>c.heads i+((if i=output then move else .stay):Motion).offset,c.tape⟩:=by
      unfold next texHierarchyOrdinaryStepMaterial
      rw [row]
      apply texHierarchyOrdinaryConfigurationExtMaterial
      · rfl
      · rfl
      · funext z
        rcases z with ⟨i,z⟩
        change (if z=c.heads i then c.tape (i,c.heads i) else c.tape (i,z))=_
        by_cases here : z=c.heads i <;> simp [here]
    have nextHead : next.heads output=if side then home+Int.ofNat n else home-Int.ofNat n:=by
      rw [actual]
      change c.heads output+((if output=output then move else .stay):Motion).offset=_
      rw [ite_eq_left rfl,head]
      have cast : Int.ofNat (n+1)=Int.ofNat n+1:=rfl
      rw [cast]
      cases side <;> simp [move,Motion.offset] <;> omega
    have nextTag : ∀ z,(next.tape (output,z)).2=decide (z=home):=by rw [actual];exact tag
    obtain ⟨done,heads,held,first⟩:=ih next (by rw [actual];exact entry) nextHead nextTag
    intro out
    have eq : out=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (n+1) next:=rfl
    rw [eq]
    refine ⟨done,?_,?_,?_⟩
    · intro i
      rw [heads i]
      by_cases atOut : i=output
      · rw [ite_eq_left atOut,ite_eq_left atOut]
      · rw [ite_eq_right atOut,ite_eq_right atOut,actual]
        change c.heads i+((if i=output then move else .stay):Motion).offset=c.heads i
        rw [ite_eq_right atOut]
        exact Int.add_zero _
    · intro i z
      rw [held i z,actual]
    · intro t ht
      cases t with
      | zero=>
        change c.state≠.inr ()
        rw [entry]
        exact Sum.inl_ne_inr
      | succ t=>
        have short : t<n+1:=by omega
        change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t next).state≠.inr ()
        exact first t short

end TwoTapes.Physical.Preparation
