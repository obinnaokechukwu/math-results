module
public import WindowTexOriginalHierarchyOrdinaryPhysicalRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- A fixed actual ordinary unary doubling controller. State 0
copies the first output mark while holding the source mark;
state 1 copies the second and advances the source. The zero
delimiter is authored on the output by one real terminal row.
No numerical input length appears in this finite table. -/
def texHierarchyPhysicalUnaryDoubleTableMaterial :
    TexHierarchyOrdinaryTableMaterial 2 (Fin 4) (Option Bool):=
  fun st xs=>
    if st=0 then
      match xs 0 with
      | some true=>⟨1,fun i=>if i=0 then xs 0 else some true,fun i=>if i=0 then .stay else .right⟩
      | some false=>⟨2,fun i=>if i=0 then xs 0 else some false,fun _=>.stay⟩
      | none=>⟨3,xs,fun _=>.stay⟩
    else if st=1 then
      match xs 0 with
      | some true=>⟨0,fun i=>if i=0 then xs 0 else some true,fun _=>.right⟩
      | _=>⟨3,xs,fun _=>.stay⟩
    else ⟨st,xs,fun _=>.stay⟩

theorem texHierarchyUnaryDoubleFirstRowMaterial (xs : Fin 2→Option Bool) (mark : xs 0=some true):
    texHierarchyPhysicalUnaryDoubleTableMaterial 0 xs=
      ⟨1,fun i=>if i=0 then xs 0 else some true,fun i=>if i=0 then .stay else .right⟩ :=by
  simp [texHierarchyPhysicalUnaryDoubleTableMaterial,mark]

theorem texHierarchyUnaryDoubleSecondRowMaterial (xs : Fin 2→Option Bool) (mark : xs 0=some true):
    texHierarchyPhysicalUnaryDoubleTableMaterial 1 xs=
      ⟨0,fun i=>if i=0 then xs 0 else some true,fun _=>.right⟩ :=by
  simp [texHierarchyPhysicalUnaryDoubleTableMaterial,mark]

theorem texHierarchyUnaryDoubleEndRowMaterial (xs : Fin 2→Option Bool) (delimiter : xs 0=some false):
    texHierarchyPhysicalUnaryDoubleTableMaterial 0 xs=
      ⟨2,fun i=>if i=0 then xs 0 else some false,fun _=>.stay⟩ :=by
  simp [texHierarchyPhysicalUnaryDoubleTableMaterial,delimiter]

/-- Exact physical two-tape source-echo and one output-cell writer.
The actual finite row chooses both motions, and nothing else is
touched. This is a reusable primitive physical correspondence,
not a charge for a hypothetical arithmetic instruction. -/
theorem texHierarchyOrdinaryCounterWriteStepMaterial {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial 2 Q Sym)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 Q Sym) (next : Q) (word : Sym)
    (move : Fin 2→TwoTapes.StagedDecoder.Motion)
    (row : T c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨next,fun i=>if i=0 then texHierarchyOrdinaryScanMaterial c 0 else word,move⟩):
    let out:=texHierarchyOrdinaryStepMaterial T c
    out.state=next ∧ out.heads 0=c.heads 0+(move 0).offset ∧ out.heads 1=c.heads 1+(move 1).offset ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧
    (∀ z,out.tape (1,z)=if z=c.heads 1 then word else c.tape (1,z)) :=by
  intro out
  have stepEq : out=⟨next,fun i=>c.heads i+(move i).offset,
      fun z=>if z.2=c.heads z.1 then if z.1=0 then texHierarchyOrdinaryScanMaterial c 0 else word else c.tape z⟩:=by
    unfold out texHierarchyOrdinaryStepMaterial
    rw [row]
  rw [stepEq]
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · intro z
    by_cases atHead : z=c.heads 0 <;> simp [atHead,texHierarchyOrdinaryScanMaterial]
  · intro z
    simp

/-- After exactly two paid doubling-row instructions, one actual
source mark has been traversed and two consecutive real output
marks have been written. The source tape remains unchanged and
all other output cells are unchanged. -/
theorem texHierarchyPhysicalUnaryDoublePairMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 4) (Option Bool))
    (mode : c.state=0) (mark : c.tape (0,c.heads 0)=some true):
    let first:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryDoubleTableMaterial c
    let out:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryDoubleTableMaterial first
    out.state=0 ∧ out.heads 0=c.heads 0+1 ∧ out.heads 1=c.heads 1+2 ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧
    (∀ z,out.tape (1,z)=if z=c.heads 1∨z=c.heads 1+1 then some true else c.tape (1,z)) :=by
  intro first out
  have firstRow : texHierarchyPhysicalUnaryDoubleTableMaterial c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨1,fun i=>if i=0 then texHierarchyOrdinaryScanMaterial c 0 else some true,
        fun i=>if i=0 then .stay else .right⟩:=by
    rw [mode]
    exact texHierarchyUnaryDoubleFirstRowMaterial _ mark
  obtain ⟨state1,h0,h1,source1,output1⟩:=texHierarchyOrdinaryCounterWriteStepMaterial
    texHierarchyPhysicalUnaryDoubleTableMaterial c 1 (some true) _ firstRow
  have h0' : first.heads 0=c.heads 0:=by exact h0.trans (Int.add_zero _)
  have h1' : first.heads 1=c.heads 1+1:=h1
  have sameMark : first.tape (0,first.heads 0)=some true:=by rw [h0',source1];exact mark
  have secondRow : texHierarchyPhysicalUnaryDoubleTableMaterial first.state (texHierarchyOrdinaryScanMaterial first)=
      ⟨0,fun i=>if i=0 then texHierarchyOrdinaryScanMaterial first 0 else some true,fun _=>.right⟩:=by
    rw [state1]
    exact texHierarchyUnaryDoubleSecondRowMaterial _ sameMark
  obtain ⟨done,final0,final1,source2,output2⟩:=texHierarchyOrdinaryCounterWriteStepMaterial
    texHierarchyPhysicalUnaryDoubleTableMaterial first 0 (some true) _ secondRow
  refine ⟨done,?_,?_,?_ ,?_⟩
  · rw [final0,h0']
    rfl
  · rw [final1,h1']
    change c.heads 1+1+1=c.heads 1+2
    omega
  · intro z
    exact (source2 z).trans (source1 z)
  · intro z
    rw [output2,h1']
    by_cases second : z=c.heads 1+1
    · simp [second]
    · rw [ite_eq_right second,output1]
      simp [second]

end TwoTapes.Physical.Preparation
