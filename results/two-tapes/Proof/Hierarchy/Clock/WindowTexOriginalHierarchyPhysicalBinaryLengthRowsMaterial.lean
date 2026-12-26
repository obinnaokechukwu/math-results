module
public import WindowTexOriginalHierarchyPhysicalUnaryDoubleRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Actual binary length counter: one output mark per present
binary digit, regardless of its Boolean value. The first blank
after the finite binary word produces the actual zero delimiter.
A fixed number of modes suffices at every input length. -/
def texHierarchyPhysicalBinaryLengthTableMaterial :
    TexHierarchyOrdinaryTableMaterial 2 (Fin 2) (Option Bool):=
  fun st xs=>
    if st=0 then
      match xs 0 with
      | some _=>⟨0,fun i=>if i=0 then xs 0 else some true,fun _=>.right⟩
      | none=>⟨1,fun i=>if i=0 then xs 0 else some false,fun _=>.stay⟩
    else ⟨st,xs,fun _=>.stay⟩

theorem texHierarchyPhysicalBinaryLengthBitRowMaterial (xs : Fin 2→Option Bool) (b : Bool) (digit : xs 0=some b):
    texHierarchyPhysicalBinaryLengthTableMaterial 0 xs=
      ⟨0,fun i=>if i=0 then xs 0 else some true,fun _=>.right⟩ :=by
  simp [texHierarchyPhysicalBinaryLengthTableMaterial,digit]

theorem texHierarchyPhysicalBinaryLengthEndRowMaterial (xs : Fin 2→Option Bool) (blank : xs 0=none):
    texHierarchyPhysicalBinaryLengthTableMaterial 0 xs=
      ⟨1,fun i=>if i=0 then xs 0 else some false,fun _=>.stay⟩ :=by
  simp [texHierarchyPhysicalBinaryLengthTableMaterial,blank]

theorem texHierarchyPhysicalBinaryLengthBitStepMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 2) (Option Bool))
    (mode : c.state=0) (b : Bool) (digit : c.tape (0,c.heads 0)=some b):
    let out:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryLengthTableMaterial c
    out.state=0 ∧ out.heads 0=c.heads 0+1 ∧ out.heads 1=c.heads 1+1 ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧
    (∀ z,out.tape (1,z)=if z=c.heads 1 then some true else c.tape (1,z)) :=by
  intro out
  have row : texHierarchyPhysicalBinaryLengthTableMaterial c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨0,fun i=>if i=0 then texHierarchyOrdinaryScanMaterial c 0 else some true,fun _=>.right⟩:=by
    rw [mode]
    exact texHierarchyPhysicalBinaryLengthBitRowMaterial _ b digit
  exact texHierarchyOrdinaryCounterWriteStepMaterial texHierarchyPhysicalBinaryLengthTableMaterial c 0 (some true) _ row

end TwoTapes.Physical.Preparation
