module
public import WindowTexOriginalHierarchyPhysicalClockRowsMaterial
public import WindowTexOriginalHierarchyPrimitiveClockMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Actual author of two physical unary singleton candidates on
tapes zero and one. One simultaneous row writes the ones and
moves right; the second writes the zeros and returns left.
There is no pre-authored delimiter premise. The independent
left blank sentinels are untouched. -/
def texHierarchyPhysicalLambdaSingletonsTableMaterial :
    TexHierarchyOrdinaryTableMaterial 12 (Fin 3) (Option Bool):=
  fun st xs=>
    if st=0 then
      ⟨1,fun i=>if i=0∨i=1 then some true else xs i,fun i=>if i=0∨i=1 then .right else .stay⟩
    else if st=1 then
      ⟨2,fun i=>if i=0∨i=1 then some false else xs i,fun i=>if i=0∨i=1 then .left else .stay⟩
    else ⟨st,xs,fun _=>.stay⟩

theorem texHierarchyPhysicalLambdaSingletonsMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 3) (Option Bool))
    (mode : c.state=0):
    let T:=texHierarchyPhysicalLambdaSingletonsTableMaterial
    let mid:=texHierarchyOrdinaryStepMaterial T c
    let out:=texHierarchyOrdinaryStepMaterial T mid
    out.state=2 ∧ out.heads=c.heads ∧
    (∀ i,i=0∨i=1 → ∀ z,out.tape (i,z)=if z=c.heads i+1 then some false else if z=c.heads i then some true else c.tape (i,z)) ∧
    (∀ i,i≠0 → i≠1 → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<2,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state≠2) :=by
  intro T mid out
  have first : mid=⟨1,fun i=>c.heads i+((if i=0∨i=1 then .right else .stay):Motion).offset,
      fun z=>if z.2=c.heads z.1 then if z.1=0∨z.1=1 then some true else c.tape (z.1,c.heads z.1) else c.tape z⟩:=by
    unfold mid T texHierarchyOrdinaryStepMaterial
    rw [mode]
    rfl
  have second : out=⟨2,fun i=>mid.heads i+((if i=0∨i=1 then .left else .stay):Motion).offset,
      fun z=>if z.2=mid.heads z.1 then if z.1=0∨z.1=1 then some false else mid.tape (z.1,mid.heads z.1) else mid.tape z⟩:=by
    have state : mid.state=1:=by rw [first]
    unfold out T texHierarchyOrdinaryStepMaterial
    rw [state]
    rfl
  rw [second]
  refine ⟨rfl,?_,?_,?_,?_⟩
  · funext i
    change mid.heads i+((if i=0∨i=1 then .left else .stay):Motion).offset=c.heads i
    by_cases selected : i=0∨i=1
    · rw [ite_eq_left selected]
      have head : mid.heads i=c.heads i+1:=by
        rw [first]
        change c.heads i+((if i=0∨i=1 then .right else .stay):Motion).offset=_
        rw [ite_eq_left selected]
        rfl
      change mid.heads i+(-1)=_
      rw [head]
      omega
    · rw [ite_eq_right selected]
      have head : mid.heads i=c.heads i:=by
        rw [first]
        change c.heads i+((if i=0∨i=1 then .right else .stay):Motion).offset=_
        rw [ite_eq_right selected]
        exact Int.add_zero _
      change mid.heads i+0=_
      rw [Int.add_zero,head]
  · intro i selected z
    have head : mid.heads i=c.heads i+1:=by
      rw [first]
      change c.heads i+((if i=0∨i=1 then .right else .stay):Motion).offset=_
      rw [ite_eq_left selected]
      rfl
    have old : mid.tape (i,z)=if z=c.heads i then some true else c.tape (i,z):=by
      rw [first]
      change (if z=c.heads i then if i=0∨i=1 then some true else c.tape (i,c.heads i) else c.tape (i,z))=_
      rw [ite_eq_left selected]
    change (if z=mid.heads i then if i=0∨i=1 then some false else mid.tape (i,mid.heads i) else mid.tape (i,z))=_
    rw [ite_eq_left selected,head,old]
  · intro i a b z
    have other : ¬(i=0∨i=1):=fun which=>which.elim a b
    have old (w : Int) : mid.tape (i,w)=c.tape (i,w):=by
      rw [first]
      change (if w=c.heads i then if i=0∨i=1 then some true else c.tape (i,c.heads i) else c.tape (i,w))=_
      rw [ite_eq_right other]
      by_cases here : w=c.heads i <;> simp [here]
    change (if z=mid.heads i then if i=0∨i=1 then some false else mid.tape (i,mid.heads i) else mid.tape (i,z))=_
    rw [ite_eq_right other]
    by_cases here : z=mid.heads i
    · rw [ite_eq_left here,old,here]
    · rw [ite_eq_right here,old]
  · intro t ht
    have which : t=0∨t=1:=by omega
    rcases which with rfl|rfl
    · change c.state≠2
      rw [mode]
      decide
    · change mid.state≠2
      rw [first]
      change (1:Fin 3)≠2
      decide

end TwoTapes.Physical.Preparation
