module
public import WindowTexOriginalHierarchyPhysicalUnaryClockCopySweepsMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryHeaderMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- One exact physical repeated-template round of the manuscript's
unary clock producer. A single old unary input mark is consumed;
the lambda-one template is copied to the real output tape and
rewound to its original leftmost cell.

Cost is precisely 2*lambda+3 ordinary unit-head physical ticks:
one input gate, lambda forward copy rows, the right delimiter row,
lambda read-only left rewind rows, and the actual left-sentinel
return row. No numeric count is stored in the finite control.
The input/template tapes and every output cell outside the newly
authored interval are unchanged. -/
theorem texHierarchyPhysicalClockCopyOneRoundMaterial (lambda : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 (Fin 5) (Option Bool))
    (mode : c.state=0) (inputMark : c.tape (0,c.heads 0)=some true)
    (template : ∀ i<lambda,c.tape (1,c.heads 1+Int.ofNat i)=some true)
    (templateEnd : c.tape (1,c.heads 1+Int.ofNat lambda)=some false)
    (templateHome : c.tape (1,c.heads 1-1)=none):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial) (2*lambda+3) c
    out.state=0 ∧ out.heads 0=c.heads 0+1 ∧ out.heads 1=c.heads 1 ∧ out.heads 2=c.heads 2+Int.ofNat lambda ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧ (∀ z,out.tape (1,z)=c.tape (1,z)) ∧
    (∀ z,out.tape (2,z)=if c.heads 2≤z∧z<c.heads 2+Int.ofNat lambda then some true else c.tape (2,z)) :=by
  intro out
  let step:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial
  let c1:=step c
  have gateRow : texHierarchyPhysicalUnaryClockCopyTableMaterial c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨1,texHierarchyOrdinaryScanMaterial c,fun i=>if i=0 then .right else .stay⟩:=by
    rw [mode]
    exact texHierarchyClockCopyInputMarkRowMaterial _ inputMark
  have gate : c1=⟨1,fun i=>c.heads i+((if i=0 then .right else .stay):TwoTapes.StagedDecoder.Motion).offset,c.tape⟩:=
    texHierarchyOrdinaryEchoMoveStepMaterial _ c 1 _ gateRow
  have mode1 : c1.state=1:=by rw [gate]
  have gate0 : c1.heads 0=c.heads 0+1:=congrArg (fun x=>x.heads 0) gate
  have gate1 : c1.heads 1=c.heads 1:=by rw [gate];exact Int.add_zero _
  have gate2 : c1.heads 2=c.heads 2:=by rw [gate];exact Int.add_zero _
  have gateTape : c1.tape=c.tape:=by rw [gate]
  have template1 : ∀ i<lambda,c1.tape (1,c1.heads 1+Int.ofNat i)=some true:=by
    intro i hi
    rw [gateTape,gate1]
    exact template i hi
  let c2:=texHierarchyPrimitiveRunMaterial step lambda c1
  obtain ⟨copyMode,copy0,copy1,copy2,copyInput,copyTemplate,copyOutput⟩:=
    texHierarchyPhysicalClockCopyMarksMaterial lambda c1 mode1 template1
  have endRead : c2.tape (1,c2.heads 1)=some false:=by
    rw [copy1,copyTemplate,gateTape,gate1]
    exact templateEnd
  let c3:=step c2
  have endRow : texHierarchyPhysicalUnaryClockCopyTableMaterial c2.state (texHierarchyOrdinaryScanMaterial c2)=
      ⟨2,texHierarchyOrdinaryScanMaterial c2,fun i=>if i=1 then .left else .stay⟩:=by
    rw [copyMode]
    exact texHierarchyClockCopyTemplateEndRowMaterial _ endRead
  have ending : c3=⟨2,fun i=>c2.heads i+((if i=1 then .left else .stay):TwoTapes.StagedDecoder.Motion).offset,c2.tape⟩:=
    texHierarchyOrdinaryEchoMoveStepMaterial _ c2 2 _ endRow
  have mode3 : c3.state=2:=by rw [ending]
  have end0 : c3.heads 0=c2.heads 0:=by rw [ending];exact Int.add_zero _
  have end1 : c3.heads 1=c2.heads 1-1:=by rw [ending];rfl
  have end2 : c3.heads 2=c2.heads 2:=by rw [ending];exact Int.add_zero _
  have endTape : c3.tape=c2.tape:=by rw [ending]
  have reverseChart : ∀ i<lambda,c3.tape (1,c3.heads 1-Int.ofNat i)=some true:=by
    intro i hi
    let j:=lambda-1-i
    have jInside : j<lambda:=by dsimp [j];omega
    have index : j+1+i=lambda:=by dsimp [j];omega
    have indexCast:=congrArg Int.ofNat index
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one] at indexCast
    rw [endTape,end1,copy1,copyTemplate,gateTape,gate1]
    have addr : c.heads 1+Int.ofNat lambda-1-Int.ofNat i=c.heads 1+Int.ofNat j:=by
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [addr]
    exact template j jInside
  let c4:=texHierarchyPrimitiveRunMaterial step lambda c3
  obtain ⟨rewindMode,rewind0,rewind1,rewind2,rewindTape⟩:=
    texHierarchyPhysicalClockRewindMarksMaterial lambda c3 mode3 reverseChart
  have leftHead : c4.heads 1=c.heads 1-1:=by
    rw [rewind1,end1,copy1,gate1]
    omega
  have homeRead : c4.tape (1,c4.heads 1)=none:=by
    rw [rewindTape,endTape,copyTemplate,gateTape,leftHead]
    exact templateHome
  let c5:=step c4
  have homeRow : texHierarchyPhysicalUnaryClockCopyTableMaterial c4.state (texHierarchyOrdinaryScanMaterial c4)=
      ⟨0,texHierarchyOrdinaryScanMaterial c4,fun i=>if i=1 then .right else .stay⟩:=by
    rw [rewindMode]
    exact texHierarchyClockCopyTemplateHomeRowMaterial _ homeRead
  have home : c5=⟨0,fun i=>c4.heads i+((if i=1 then .right else .stay):TwoTapes.StagedDecoder.Motion).offset,c4.tape⟩:=
    texHierarchyOrdinaryEchoMoveStepMaterial _ c4 0 _ homeRow
  have paid1 : texHierarchyPrimitiveRunMaterial step 1 c=c1:=rfl
  have paid2 : texHierarchyPrimitiveRunMaterial step (1+lambda) c=c2:=by
    rw [texHierarchyPrimitiveRunAppendMaterial,paid1]
  have paid3 : texHierarchyPrimitiveRunMaterial step (1+lambda+1) c=c3:=by
    rw [texHierarchyPrimitiveRunAppendMaterial,paid2]
    rfl
  have paid4 : texHierarchyPrimitiveRunMaterial step (1+lambda+1+lambda) c=c4:=by
    rw [texHierarchyPrimitiveRunAppendMaterial,paid3]
  have paid5 : texHierarchyPrimitiveRunMaterial step (1+lambda+1+lambda+1) c=c5:=by
    rw [texHierarchyPrimitiveRunAppendMaterial,paid4]
    rfl
  have count : 1+lambda+1+lambda+1=2*lambda+3:=by omega
  rw [count] at paid5
  have reached : out=c5:=paid5
  rw [reached,home]
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · change c4.heads 0+0=c.heads 0+1
    rw [Int.add_zero,rewind0,end0,copy0,gate0]
  · change c4.heads 1+1=c.heads 1
    rw [leftHead];omega
  · change c4.heads 2+0=c.heads 2+Int.ofNat lambda
    rw [Int.add_zero,rewind2,end2,copy2,gate2]
  · intro z
    rw [rewindTape,endTape,copyInput,gateTape]
  · intro z
    rw [rewindTape,endTape,copyTemplate,gateTape]
  · intro z
    rw [rewindTape,endTape,copyOutput,gateTape,gate2]

end TwoTapes.Physical.Preparation
