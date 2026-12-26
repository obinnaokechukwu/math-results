module
public import WindowTexOriginalHierarchyPhysicalUnaryClockCopyRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- A fixed read-only key field reset bank. Both heads enter on
their actual zero delimiters. The table head advances to the
next field, while the scratch key head moves left across its
ones. On the independent blank sentinel it bounces right to
the first key cell. The comparison bit is retained in finite
control for the subsequent key (or the row-skip route). -/
def texHierarchyPhysicalFieldRewindTableMaterial :
    TexHierarchyOrdinaryTableMaterial 2 (Bool×Fin 4) (Option Bool):=
  fun st xs=>
    if st.2=0 then
      if xs 0=some false∧xs 1=some false then
        ⟨(st.1,1),xs,fun i=>if i=0 then .right else .left⟩
      else ⟨(st.1,3),xs,fun _=>.stay⟩
    else if st.2=1 then
      match xs 1 with
      | some true=>⟨st,xs,fun i=>if i=0 then .stay else .left⟩
      | none=>⟨(st.1,2),xs,fun i=>if i=0 then .stay else .right⟩
      | some false=>⟨(st.1,3),xs,fun _=>.stay⟩
    else ⟨st,xs,fun _=>.stay⟩

theorem texHierarchyPhysicalFieldRewindLaunchMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Bool×Fin 4) (Option Bool))
    (b : Bool) (mode : c.state=(b,0))
    (tableEnd : c.tape (0,c.heads 0)=some false)
    (keyEnd : c.tape (1,c.heads 1)=some false):
    texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFieldRewindTableMaterial c=
      ⟨(b,1),fun i=>c.heads i+((if i=0 then .right else .left):Motion).offset,c.tape⟩ :=by
  apply texHierarchyOrdinaryEchoMoveStepMaterial
  rw [mode]
  simp [texHierarchyPhysicalFieldRewindTableMaterial,texHierarchyOrdinaryScanMaterial,tableEnd,keyEnd]

theorem texHierarchyPhysicalFieldRewindMarkMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Bool×Fin 4) (Option Bool))
    (b : Bool) (mode : c.state=(b,1))
    (mark : c.tape (1,c.heads 1)=some true):
    texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFieldRewindTableMaterial c=
      ⟨(b,1),fun i=>c.heads i+((if i=0 then .stay else .left):Motion).offset,c.tape⟩ :=by
  apply texHierarchyOrdinaryEchoMoveStepMaterial
  rw [mode]
  simp [texHierarchyPhysicalFieldRewindTableMaterial,texHierarchyOrdinaryScanMaterial,mark]

theorem texHierarchyPhysicalFieldRewindHomeMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Bool×Fin 4) (Option Bool))
    (b : Bool) (mode : c.state=(b,1))
    (sentinel : c.tape (1,c.heads 1)=none):
    texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFieldRewindTableMaterial c=
      ⟨(b,2),fun i=>c.heads i+((if i=0 then .stay else .right):Motion).offset,c.tape⟩ :=by
  apply texHierarchyOrdinaryEchoMoveStepMaterial
  rw [mode]
  simp [texHierarchyPhysicalFieldRewindTableMaterial,texHierarchyOrdinaryScanMaterial,sentinel]

end TwoTapes.Physical.Preparation
