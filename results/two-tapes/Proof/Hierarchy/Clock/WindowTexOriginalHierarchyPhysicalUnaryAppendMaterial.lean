module
public import WindowTexOriginalHierarchyPhysicalClockRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- One actual unary candidate increment at its attained zero
delimiter. The first row writes a one and advances the selected
head, the second row writes the actual next zero delimiter.
Every unrelated tape and head is preserved. -/
def texHierarchyPhysicalUnaryAppendTableMaterial {p : Nat} (i0 : Fin p):
    TexHierarchyOrdinaryTableMaterial p (Fin 4) (Option Bool):=
  fun st xs=>
    if st=0 then
      if xs i0=some false then
        ⟨1,fun i=>if i=i0 then some true else xs i,fun i=>if i=i0 then .right else .stay⟩
      else ⟨3,xs,fun _=>.stay⟩
    else if st=1 then ⟨2,fun i=>if i=i0 then some false else xs i,fun _=>.stay⟩
    else ⟨st,xs,fun _=>.stay⟩

/-- Exact physical one-cell write, and bytewise custody of each
other tape. This row correspondence works at arbitrary fixed
tape index without treating the written address as control. -/
theorem texHierarchyOrdinarySingleWriteStepMaterial {p : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym)
    (i0 : Fin p) (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym)
    (next : Q) (word : Sym) (move : Fin p→Motion)
    (row : T c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨next,fun i=>if i=i0 then word else texHierarchyOrdinaryScanMaterial c i,move⟩):
    let out:=texHierarchyOrdinaryStepMaterial T c
    out.state=next ∧ (∀ i,out.heads i=c.heads i+(move i).offset) ∧
    (∀ z,out.tape (i0,z)=if z=c.heads i0 then word else c.tape (i0,z)) ∧
    (∀ i,i≠i0 → ∀ z,out.tape (i,z)=c.tape (i,z)) :=by
  intro out
  have actual : out=⟨next,fun i=>c.heads i+(move i).offset,
      fun z=>if z.2=c.heads z.1 then if z.1=i0 then word else texHierarchyOrdinaryScanMaterial c z.1
        else c.tape z⟩:=by
    unfold out texHierarchyOrdinaryStepMaterial
    rw [row]
  rw [actual]
  refine ⟨rfl,fun _=>rfl,?_,?_⟩
  · intro z
    change (if z=c.heads i0 then if i0=i0 then word else texHierarchyOrdinaryScanMaterial c i0
      else c.tape (i0,z))=_
    rw [ite_eq_left rfl]
  · intro i other z
    change (if z=c.heads i then if i=i0 then word else texHierarchyOrdinaryScanMaterial c i else c.tape (i,z))=_
    rw [ite_eq_right other]
    by_cases here : z=c.heads i <;> simp [here,texHierarchyOrdinaryScanMaterial]

theorem texHierarchyPhysicalUnaryAppendMaterial {p : Nat} (i0 : Fin p)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4) (Option Bool))
    (mode : c.state=0) (delimiter : c.tape (i0,c.heads i0)=some false):
    let step:=texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryAppendTableMaterial i0)
    let mid:=step c
    let out:=step mid
    out.state=2 ∧ out.heads i0=c.heads i0+1 ∧ (∀ i,i≠i0 → out.heads i=c.heads i) ∧
    (∀ z,out.tape (i0,z)=if z=c.heads i0+1 then some false else if z=c.heads i0 then some true else c.tape (i0,z)) ∧
    (∀ i,i≠i0 → ∀ z,out.tape (i,z)=c.tape (i,z)) :=by
  intro step mid out
  let T:=texHierarchyPhysicalUnaryAppendTableMaterial i0
  have row1 : T c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨1,fun i=>if i=i0 then some true else texHierarchyOrdinaryScanMaterial c i,
        fun i=>if i=i0 then .right else .stay⟩:=by
    rw [mode]
    simp [T,texHierarchyPhysicalUnaryAppendTableMaterial,texHierarchyOrdinaryScanMaterial,delimiter]
  obtain ⟨state1,h1,tape1,other1⟩:=texHierarchyOrdinarySingleWriteStepMaterial T i0 c 1 (some true) _ row1
  have head1 : mid.heads i0=c.heads i0+1:=by
    change mid.heads i0=c.heads i0+1
    have exactHead : mid.heads i0=c.heads i0+((if i0=i0 then .right else .stay):Motion).offset:=h1 i0
    rw [exactHead,ite_eq_left rfl]
    rfl
  have row2 : T mid.state (texHierarchyOrdinaryScanMaterial mid)=
      ⟨2,fun i=>if i=i0 then some false else texHierarchyOrdinaryScanMaterial mid i,fun _=>.stay⟩:=by
    rw [show mid.state=1 from state1]
    rfl
  obtain ⟨done,h2,tape2,other2⟩:=texHierarchyOrdinarySingleWriteStepMaterial T i0 mid 2 (some false) _ row2
  refine ⟨done,?_,?_,?_,?_⟩
  · have physical : out.heads i0=mid.heads i0+0:=h2 i0
    rw [physical,Int.add_zero,head1]
  · intro i other
    have physical : out.heads i=mid.heads i+0:=h2 i
    have held : mid.heads i=c.heads i+((if i=i0 then .right else .stay):Motion).offset:=h1 i
    rw [physical,Int.add_zero,held,ite_eq_right other]
    exact Int.add_zero _
  · intro z
    have finalTape : out.tape (i0,z)=if z=mid.heads i0 then some false else mid.tape (i0,z):=tape2 z
    have oldTape : mid.tape (i0,z)=if z=c.heads i0 then some true else c.tape (i0,z):=tape1 z
    rw [finalTape,head1,oldTape]
  · intro i other z
    exact (other2 i other z).trans (other1 i other z)

end TwoTapes.Physical.Preparation
