module
public import WindowTexOriginalHierarchyPhysicalUnaryClockCopyRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Literal physical unary ≤ comparator, used for the integer
clock test J²≤λ²V. While both real marks are present, move both
heads once. A left delimiter means the relation is true; a
right delimiter with one left mark remaining means false.
No length is held in finite control. -/
def texHierarchyPhysicalUnaryLECompareTableMaterial :
    TexHierarchyOrdinaryTableMaterial 2 (Fin 4) (Option Bool):=
  fun st xs=>
    if st=0 then
      match xs 0,xs 1 with
      | some true,some true=>⟨0,xs,fun _=>.right⟩
      | some false,some _=>⟨1,xs,fun _=>.stay⟩
      | some true,some false=>⟨2,xs,fun _=>.stay⟩
      | _,_=>⟨3,xs,fun _=>.stay⟩
    else ⟨st,xs,fun _=>.stay⟩

theorem texHierarchyPhysicalUnaryLEBothMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 4) (Option Bool))
    (mode : c.state=0) (left : c.tape (0,c.heads 0)=some true) (right : c.tape (1,c.heads 1)=some true):
    texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryLECompareTableMaterial c=
      ⟨0,fun i=>c.heads i+(Motion.right).offset,c.tape⟩ :=by
  apply texHierarchyOrdinaryEchoMoveStepMaterial
  rw [mode]
  simp [texHierarchyPhysicalUnaryLECompareTableMaterial,texHierarchyOrdinaryScanMaterial,left,right]

theorem texHierarchyPhysicalUnaryLEEndMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 4) (Option Bool))
    (mode : c.state=0) (l r : Bool) (notBoth : ¬(l=true∧r=true))
    (left : c.tape (0,c.heads 0)=some l) (right : c.tape (1,c.heads 1)=some r):
    texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryLECompareTableMaterial c=
      ⟨if l=false then 1 else 2,fun i=>c.heads i+(Motion.stay).offset,c.tape⟩ :=by
  apply texHierarchyOrdinaryEchoMoveStepMaterial
  rw [mode]
  cases l <;> cases r <;> simp_all [texHierarchyPhysicalUnaryLECompareTableMaterial,texHierarchyOrdinaryScanMaterial]

end TwoTapes.Physical.Preparation
