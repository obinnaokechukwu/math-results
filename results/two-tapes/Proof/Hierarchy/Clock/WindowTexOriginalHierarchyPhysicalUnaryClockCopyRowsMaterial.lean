module
public import WindowTexOriginalHierarchyOrdinaryPhysicalRowsMaterial
public import WindowTexOriginalHierarchyPhysicalClockRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Fixed three-tape producer for the manuscript's final integer
clock construction. Tape 0 is the unary input length; tape 1 is a
read-only template of lambda>0 ones bounded on the left by a blank
and on the right by a zero; tape 2 is the output unary clock.
State 0 takes one input mark, 1 copies a template mark, 2 rewinds
the template, 3 stops, 4 rejects malformed symbols.

There is no numeric n or lambda in the finite control. Each copy
tick creates exactly one real clock mark; a completed template
rewinds before another input mark can be accepted. -/
def texHierarchyPhysicalUnaryClockCopyTableMaterial :
    TexHierarchyOrdinaryTableMaterial 3 (Fin 5) (Option Bool):=
  fun st xs=>
    if st=0 then
      match xs 0 with
      | some true=>⟨1,xs,fun i=>if i=0 then .right else .stay⟩
      | some false=>⟨3,fun i=>if i=2 then some false else xs i,fun _=>.stay⟩
      | none=>⟨4,xs,fun _=>.stay⟩
    else if st=1 then
      match xs 1 with
      | some true=>⟨1,fun i=>if i=2 then some true else xs i,fun i=>if i=0 then .stay else .right⟩
      | some false=>⟨2,xs,fun i=>if i=1 then .left else .stay⟩
      | none=>⟨4,xs,fun _=>.stay⟩
    else if st=2 then
      match xs 1 with
      | some true=>⟨2,xs,fun i=>if i=1 then .left else .stay⟩
      | none=>⟨0,xs,fun i=>if i=1 then .right else .stay⟩
      | some false=>⟨4,xs,fun _=>.stay⟩
    else ⟨st,xs,fun _=>.stay⟩

theorem texHierarchyClockCopyInputMarkRowMaterial (xs : Fin 3→Option Bool) (mark : xs 0=some true):
    texHierarchyPhysicalUnaryClockCopyTableMaterial 0 xs=
      ⟨1,xs,fun i=>if i=0 then .right else .stay⟩ :=by
  simp [texHierarchyPhysicalUnaryClockCopyTableMaterial,mark]

theorem texHierarchyClockCopyInputEndRowMaterial (xs : Fin 3→Option Bool) (delimiter : xs 0=some false):
    texHierarchyPhysicalUnaryClockCopyTableMaterial 0 xs=
      ⟨3,fun i=>if i=2 then some false else xs i,fun _=>.stay⟩ :=by
  simp [texHierarchyPhysicalUnaryClockCopyTableMaterial,delimiter]

theorem texHierarchyClockCopyTemplateMarkRowMaterial (xs : Fin 3→Option Bool) (mark : xs 1=some true):
    texHierarchyPhysicalUnaryClockCopyTableMaterial 1 xs=
      ⟨1,fun i=>if i=2 then some true else xs i,fun i=>if i=0 then .stay else .right⟩ :=by
  simp [texHierarchyPhysicalUnaryClockCopyTableMaterial,mark]

theorem texHierarchyClockCopyTemplateEndRowMaterial (xs : Fin 3→Option Bool) (delimiter : xs 1=some false):
    texHierarchyPhysicalUnaryClockCopyTableMaterial 1 xs=
      ⟨2,xs,fun i=>if i=1 then .left else .stay⟩ :=by
  simp [texHierarchyPhysicalUnaryClockCopyTableMaterial,delimiter]

theorem texHierarchyClockCopyTemplateRewindRowMaterial (xs : Fin 3→Option Bool) (mark : xs 1=some true):
    texHierarchyPhysicalUnaryClockCopyTableMaterial 2 xs=
      ⟨2,xs,fun i=>if i=1 then .left else .stay⟩ :=by
  simp [texHierarchyPhysicalUnaryClockCopyTableMaterial,mark]

theorem texHierarchyClockCopyTemplateHomeRowMaterial (xs : Fin 3→Option Bool) (sentinel : xs 1=none):
    texHierarchyPhysicalUnaryClockCopyTableMaterial 2 xs=
      ⟨0,xs,fun i=>if i=1 then .right else .stay⟩ :=by
  simp [texHierarchyPhysicalUnaryClockCopyTableMaterial,sentinel]

/-- Generic actual echo/movement primitive, used by the producer's
input gate, template rewind and left-sentinel return without any
synthetic work tick. -/
theorem texHierarchyOrdinaryEchoMoveStepMaterial {p : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym) (next : Q)
    (move : Fin p→TwoTapes.StagedDecoder.Motion)
    (row : T c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨next,texHierarchyOrdinaryScanMaterial c,move⟩):
    texHierarchyOrdinaryStepMaterial T c=
      ⟨next,fun i=>c.heads i+(move i).offset,c.tape⟩ :=by
  unfold texHierarchyOrdinaryStepMaterial
  rw [row]
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · rfl
  · funext z
    rcases z with ⟨i,z⟩
    change (if z=c.heads i then c.tape (i,c.heads i) else c.tape (i,z))=c.tape (i,z)
    by_cases atHead : z=c.heads i <;> simp [atHead]

end TwoTapes.Physical.Preparation
