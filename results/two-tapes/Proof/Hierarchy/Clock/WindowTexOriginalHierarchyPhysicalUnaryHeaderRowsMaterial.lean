module
public import WindowTexOriginalHierarchyOrdinaryPhysicalRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Fixed three-state physical field reader. Tape 0 contains the
description bits (none represents the ordinary blank/end); tape 1
receives unary length marks. Control 0 reads, 1 stops after the
delimiter, 2 rejects a truncated field. No length is stored in
finite control and the description tape is never changed. -/
def texHierarchyPhysicalUnaryHeaderTableMaterial :
    TexHierarchyOrdinaryTableMaterial 2 (Fin 3) (Option Bool):=
  fun st xs=>if st=0 then
    match xs 0 with
    | some true=>⟨0,fun i=>if i=0 then xs 0 else some true,fun _=>.right⟩
    | some false=>⟨1,fun i=>if i=0 then xs 0 else some false,fun i=>if i=0 then .right else .stay⟩
    | none=>⟨2,xs,fun _=>.stay⟩
  else ⟨st,xs,fun _=>.stay⟩

/-- Each leading one is read in one actual physical tick, writes
one mark to tape 1, and moves both heads once. All other counter
cells and the entire description tape are unchanged. -/
theorem texHierarchyPhysicalUnaryHeaderOneStepMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 3) (Option Bool))
    (mode : c.state=0) (one : c.tape (0,c.heads 0)=some true):
    let out:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryHeaderTableMaterial c
    out.state=0 ∧ out.heads 0=c.heads 0+1 ∧ out.heads 1=c.heads 1+1 ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧
    (∀ z,out.tape (1,z)=if z=c.heads 1 then some true else c.tape (1,z)) :=by
  intro out
  let xs:=texHierarchyOrdinaryScanMaterial c
  have row : texHierarchyPhysicalUnaryHeaderTableMaterial c.state xs=
      ⟨0,fun i=>if i=0 then xs 0 else some true,fun _=>.right⟩:=by
    simp [texHierarchyPhysicalUnaryHeaderTableMaterial,mode,xs,texHierarchyOrdinaryScanMaterial,one]
  have stepEq : out=⟨0,fun i=>c.heads i+1,fun z=>if z.2=c.heads z.1 then
      if z.1=0 then xs 0 else some true else c.tape z⟩:=by
    unfold out texHierarchyOrdinaryStepMaterial
    change (let r:=texHierarchyPhysicalUnaryHeaderTableMaterial c.state xs
      ; ⟨r.state,fun i=>c.heads i+(r.move i).offset,
        fun z=>if z.2=c.heads z.1 then r.write z.1 else c.tape z⟩ :
        TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 3) (Option Bool))=_
    rw [row]
    rfl
  rw [stepEq]
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · intro z
    by_cases atHead : z=c.heads 0 <;> simp [atHead,xs,texHierarchyOrdinaryScanMaterial]
  · intro z
    simp

/-- The delimiter is itself one paid row, not another unary length
mark: head 0 advances to the following description symbol,
head 1 stays on the actual counter end delimiter, and the reader
stops in control 1. -/
theorem texHierarchyPhysicalUnaryHeaderDelimiterStepMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 3) (Option Bool))
    (mode : c.state=0) (delimiter : c.tape (0,c.heads 0)=some false):
    let out:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryHeaderTableMaterial c
    out.state=1 ∧ out.heads 0=c.heads 0+1 ∧ out.heads 1=c.heads 1 ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧
    (∀ z,out.tape (1,z)=if z=c.heads 1 then some false else c.tape (1,z)) :=by
  intro out
  let xs:=texHierarchyOrdinaryScanMaterial c
  have row : texHierarchyPhysicalUnaryHeaderTableMaterial c.state xs=
      ⟨1,fun i=>if i=0 then xs 0 else some false,fun i=>if i=0 then .right else .stay⟩:=by
    simp [texHierarchyPhysicalUnaryHeaderTableMaterial,mode,xs,texHierarchyOrdinaryScanMaterial,delimiter]
  have stepEq : out=⟨1,fun i=>c.heads i+((if i=0 then .right else .stay):TwoTapes.StagedDecoder.Motion).offset,
      fun z=>if z.2=c.heads z.1 then if z.1=0 then xs 0 else some false else c.tape z⟩:=by
    unfold out texHierarchyOrdinaryStepMaterial
    change (let r:=texHierarchyPhysicalUnaryHeaderTableMaterial c.state xs
      ; ⟨r.state,fun i=>c.heads i+(r.move i).offset,
        fun z=>if z.2=c.heads z.1 then r.write z.1 else c.tape z⟩ :
        TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 3) (Option Bool))=_
    rw [row]
  rw [stepEq]
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact Int.add_zero _
  · intro z
    by_cases atHead : z=c.heads 0 <;> simp [atHead,xs,texHierarchyOrdinaryScanMaterial]
  · intro z
    simp

end TwoTapes.Physical.Preparation
