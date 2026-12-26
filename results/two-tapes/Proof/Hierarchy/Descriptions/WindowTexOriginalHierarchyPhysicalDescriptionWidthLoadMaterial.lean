module
public import WindowTexOriginalHierarchyPhysicalPayloadCopyHomeMaterial
public import WindowTexOriginalHierarchyPhysicalLambdaFrameMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryAppendMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- The description header has already supplied the actual
width field. Erase only its consumed delimiter and move the
description head back to the first labeled table cell.
This creates the independent real blank sentinel required
by the subsequent measured description searches. -/
def texHierarchyPhysicalDescriptionHeaderClearTableMaterial {p : Nat} (d : Fin p):
    TexHierarchyOrdinaryTableMaterial p (Fin 3) (Option Bool):=
  fun q xs=>
    if q=0 then ⟨1,xs,fun i=>if i=d then .left else .stay⟩
    else if q=1 then ⟨2,fun i=>if i=d then none else xs i,fun i=>if i=d then .right else .stay⟩
    else ⟨2,xs,fun _=>.stay⟩

theorem texHierarchyPhysicalDescriptionHeaderClearMaterial {p : Nat} (d : Fin p)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 3) (Option Bool)) (entry : c.state=0):
    let T:=texHierarchyPhysicalDescriptionHeaderClearTableMaterial d
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) 2 c
    out.state=2 ∧ out.heads=c.heads ∧
    (∀ z,out.tape (d,z)=if z=c.heads d-1 then none else c.tape (d,z)) ∧
    (∀ i,i≠d →∀ z,out.tape (i,z)=c.tape (i,z)):=by
  intro T out
  let mid:=texHierarchyOrdinaryStepMaterial T c
  have r0 : T c.state (texHierarchyOrdinaryScanMaterial c)=⟨1,texHierarchyOrdinaryScanMaterial c,fun i=>if i=d then .left else .stay⟩:=by rw [entry] <;> rfl
  have actual : mid=⟨1,fun i=>c.heads i+((if i=d then .left else .stay):TwoTapes.StagedDecoder.Motion).offset,c.tape⟩:=
    texHierarchyOrdinaryEchoMoveStepMaterial T c 1 _ r0
  have h0 (i : Fin p) : mid.heads i=c.heads i+((if i=d then .left else .stay):TwoTapes.StagedDecoder.Motion).offset:=by rw [actual]
  have hD : mid.heads d=c.heads d-1:=by rw [h0,ite_eq_left rfl] <;> rfl
  have tape : mid.tape=c.tape:=congrArg (fun v=>v.tape) actual
  have r1 : T mid.state (texHierarchyOrdinaryScanMaterial mid)=
      ⟨2,fun i=>if i=d then none else texHierarchyOrdinaryScanMaterial mid i,fun i=>if i=d then .right else .stay⟩:=by
    rw [show mid.state=1 from congrArg (fun v=>v.state) actual] <;> rfl
  obtain ⟨done,head,cell,other⟩:=texHierarchyOrdinarySingleWriteStepMaterial T d mid 2 none _ r1
  refine ⟨done,?_,?_,?_⟩
  · funext i
    change (texHierarchyOrdinaryStepMaterial T mid).heads i=c.heads i
    rw [head i,h0]
    by_cases eq : i=d
    · rw [ite_eq_left eq,ite_eq_left eq];change c.heads i-1+1=_;omega
    · rw [ite_eq_right eq,ite_eq_right eq];exact (Int.add_zero _).trans (Int.add_zero _)
  · intro z
    change (texHierarchyOrdinaryStepMaterial T mid).tape (d,z)=_
    rw [cell z,hD,tape]
  · intro i hi z
    change (texHierarchyOrdinaryStepMaterial T mid).tape (i,z)=_
    rw [other i hi z,tape]

def texHierarchyPhysicalDescriptionWidthLoadGateMaterial (q : Fin 3⊕Fin 4):Option (Fin 3):=
  match q with
  | .inr j=>if j=2 then some 0 else none
  | _=>none

def texHierarchyPhysicalDescriptionWidthLoadTableMaterial {p : Nat} (description width : Fin p):
    TexHierarchyOrdinaryTableMaterial p ((Fin 3⊕Fin 4)⊕Fin 3) (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial (texHierarchyPhysicalPayloadCopyHomeTableMaterial description width)
    (texHierarchyPhysicalDescriptionHeaderClearTableMaterial description) texHierarchyPhysicalDescriptionWidthLoadGateMaterial

/-- An attained copied description physically yields its
unary alphabet width, now with the actual width at its home
and the labeled-description suffix at its own blank sentinel.
The first field is removed only in the copied description. -/
theorem texHierarchyPhysicalDescriptionWidthLoadMaterial {p : Nat} (d w : Fin p) (apart : d≠w) (a : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 3) (Option Bool)) (entry : c.state=0)
    (marks : ∀ i<a,c.tape (d,c.heads d+Int.ofNat i)=some true)
    (delimiter : c.tape (d,c.heads d+Int.ofNat a)=some false)
    (sentinel : c.tape (w,c.heads w-1)=none):
    let paid:=a+1+1+(a+2)+1+2
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalDescriptionWidthLoadTableMaterial d w))
      paid (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))
    out.state=.inr 2 ∧ out.heads d=c.heads d+Int.ofNat (a+1) ∧ out.heads w=c.heads w ∧
    TexHierarchyPhysicalUnaryOperandMaterial out w (out.heads w) a ∧
    out.tape (d,out.heads d-1)=none ∧
    (∀ z,out.heads d≤z →out.tape (d,z)=c.tape (d,z)) ∧
    (∀ i,i≠d → i≠w →out.heads i=c.heads i) ∧
    (∀ i,i≠d → i≠w →∀ z,out.tape (i,z)=c.tape (i,z)):=by
  intro paid out
  let T:=texHierarchyPhysicalPayloadCopyHomeTableMaterial d w
  let U:=texHierarchyPhysicalDescriptionHeaderClearTableMaterial d
  let cut:=a+1+1+(a+2)
  let seed : TexHierarchyOrdinaryConfigurationMaterial p (Fin 3⊕Fin 4) (Option Bool):=texHierarchyOrdinaryRetagMaterial Sum.inl c
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) cut seed
  obtain ⟨done,hd,hw,desc,marksW,delimiterW,homeW,_exterior,park,echo,first⟩:=
    texHierarchyPhysicalPayloadCopyHomeMaterial d w apart a c entry marks delimiter sentinel
  have early : ∀ t<cut,texHierarchyPhysicalDescriptionWidthLoadGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state
    change texHierarchyPhysicalDescriptionWidthLoadGateMaterial st=none
    have ne : st≠.inr 2:=first t ht
    cases eq : st with
    | inl _=>rfl
    | inr j=>
      have neq : j≠2:=by intro same;exact ne (by rw [eq,same])
      simp [texHierarchyPhysicalDescriptionWidthLoadGateMaterial,neq]
  have hit : texHierarchyPhysicalDescriptionWidthLoadGateMaterial mid.state=some 0:=by rw [show mid.state=.inr 2 from done] <;> rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial p (Fin 3) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) 2 next
  obtain ⟨term,heads,cell,other⟩:=texHierarchyPhysicalDescriptionHeaderClearMaterial d next rfl
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalDescriptionWidthLoadGateMaterial seed cut 2 0 early hit
  have sameHeads : out.heads=mid.heads:=by rw [actual];exact heads
  have widthTape : ∀ z,out.tape (w,z)=mid.tape (w,z):=by intro z;rw [actual];exact other w (Ne.symm apart) z
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr term
  · rw [sameHeads];exact hd
  · rw [sameHeads];exact hw
  · rw [sameHeads]
    refine ⟨?_,?_,?_⟩
    · intro i hi;rw [widthTape];exact marksW i hi
    · rw [widthTape];exact delimiterW
    · rw [widthTape];exact homeW
  · rw [sameHeads,actual]
    exact (cell (mid.heads d-1)).trans (by rw [ite_eq_left rfl])
  · intro z hz
    have after : z≠mid.heads d-1:=by rw [sameHeads] at hz;omega
    rw [actual]
    exact (cell z).trans ((ite_eq_right after).trans (desc z))
  · intro i hi hj;rw [sameHeads];exact park i hi hj
  · intro i hi hj z;rw [actual];exact (other i hi z).trans (echo i hi hj z)

end TwoTapes.Physical.Preparation
