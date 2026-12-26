module
public import WindowTexOriginalHierarchyPhysicalUnaryClockCopyRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Fixed read-only unary head reset. The first paid row steps
left from the attained comparison/product boundary, independent
of that boundary bit. The head then traverses its preceding
ones and bounces right from the independently placed blank
sentinel. All other heads and all cells are held. -/
def texHierarchyPhysicalUnaryHomeTableMaterial {p : Nat} (i0 : Fin p):
    TexHierarchyOrdinaryTableMaterial p (Fin 4) (Option Bool):=
  fun st xs=>
    if st=0 then ⟨1,xs,fun i=>if i=i0 then .left else .stay⟩
    else if st=1 then
      match xs i0 with
      | some true=>⟨1,xs,fun i=>if i=i0 then .left else .stay⟩
      | none=>⟨2,xs,fun i=>if i=i0 then .right else .stay⟩
      | some false=>⟨3,xs,fun _=>.stay⟩
    else ⟨st,xs,fun _=>.stay⟩

theorem texHierarchyPhysicalUnaryHomeLaunchMaterial {p : Nat} (i0 : Fin p)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4) (Option Bool)) (mode : c.state=0):
    texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryHomeTableMaterial i0) c=
      ⟨1,fun i=>c.heads i+((if i=i0 then .left else .stay):Motion).offset,c.tape⟩ :=by
  apply texHierarchyOrdinaryEchoMoveStepMaterial
  rw [mode]
  rfl

theorem texHierarchyPhysicalUnaryHomeMarkMaterial {p : Nat} (i0 : Fin p)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4) (Option Bool)) (mode : c.state=1)
    (mark : c.tape (i0,c.heads i0)=some true):
    texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryHomeTableMaterial i0) c=
      ⟨1,fun i=>c.heads i+((if i=i0 then .left else .stay):Motion).offset,c.tape⟩ :=by
  apply texHierarchyOrdinaryEchoMoveStepMaterial
  rw [mode]
  simp [texHierarchyPhysicalUnaryHomeTableMaterial,texHierarchyOrdinaryScanMaterial,mark]

theorem texHierarchyPhysicalUnaryHomeReturnMaterial {p : Nat} (i0 : Fin p)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4) (Option Bool)) (mode : c.state=1)
    (sentinel : c.tape (i0,c.heads i0)=none):
    texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryHomeTableMaterial i0) c=
      ⟨2,fun i=>c.heads i+((if i=i0 then .right else .stay):Motion).offset,c.tape⟩ :=by
  apply texHierarchyOrdinaryEchoMoveStepMaterial
  rw [mode]
  simp [texHierarchyPhysicalUnaryHomeTableMaterial,texHierarchyOrdinaryScanMaterial,sentinel]

end TwoTapes.Physical.Preparation
