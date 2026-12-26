module
public import WindowTexOriginalHierarchyPhysicalClockRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- A stationary echo row only changes ordinary finite control; its
actual physical work tape and heads are unchanged at every address. -/
theorem texHierarchyOrdinaryEchoRetagStepMaterial {p : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym) (next : Q)
    (row : T c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨next,texHierarchyOrdinaryScanMaterial c,fun _=>.stay⟩):
    texHierarchyOrdinaryStepMaterial T c={c with state:=next} :=by
  unfold texHierarchyOrdinaryStepMaterial
  rw [row]
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · funext i
    exact Int.add_zero _
  · funext z
    rcases z with ⟨i,z⟩
    change (if z=c.heads i then c.tape (i,c.heads i) else c.tape (i,z))=c.tape (i,z)
    by_cases atHead : z=c.heads i <;> simp [atHead]

def texHierarchyClockedPhysicalFinishMaterial {p : Nat} {Q Sym : Type}
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym) (marks : Int→Bool)
    (clockHead : Int) (verdict : Bool):
    TexHierarchyOrdinaryConfigurationMaterial (p+1) (Q⊕Bool) (Sym⊕Bool):=
  {texHierarchyClockedPhysicalLiftMaterial c marks clockHead with state:=.inr verdict}

/-- A valid decided interpreter under a live clock mark takes one
actual final stationary physical row, preserving all interpreter
and unary clock tape cells. -/
theorem texHierarchyClockedPhysicalDecisionStepMaterial {p : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym) (answer : Q→Option Bool) (blank : Sym)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym) (marks : Int→Bool) (clockHead : Int)
    (b : Bool) (mark : marks clockHead=true) (decided : answer c.state=some b):
    texHierarchyOrdinaryStepMaterial (texHierarchyClockedPhysicalTableMaterial T answer blank)
      (texHierarchyClockedPhysicalLiftMaterial c marks clockHead)=
    texHierarchyClockedPhysicalFinishMaterial c marks clockHead (!b) :=by
  let before:=texHierarchyClockedPhysicalLiftMaterial c marks clockHead
  let xs:=texHierarchyOrdinaryScanMaterial before
  have clockRead : xs (Fin.last p)=.inr true:=by
    simp only [xs,texHierarchyOrdinaryScanMaterial,before,texHierarchyClockedPhysicalLiftMaterial,Fin.lastCases_last,mark]
  have row:=texHierarchyClockedPhysicalDecisionRowMaterial T answer blank c.state xs b clockRead decided
  exact texHierarchyOrdinaryEchoRetagStepMaterial (texHierarchyClockedPhysicalTableMaterial T answer blank) before (.inr (!b)) row

/-- At an exhausted clock, one actual final stationary row rejects
and does not execute the old interpreter's next instruction. -/
theorem texHierarchyClockedPhysicalTimeoutStepMaterial {p : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym) (answer : Q→Option Bool) (blank : Sym)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym) (marks : Int→Bool) (clockHead : Int)
    (empty : marks clockHead=false):
    texHierarchyOrdinaryStepMaterial (texHierarchyClockedPhysicalTableMaterial T answer blank)
      (texHierarchyClockedPhysicalLiftMaterial c marks clockHead)=
    texHierarchyClockedPhysicalFinishMaterial c marks clockHead false :=by
  let before:=texHierarchyClockedPhysicalLiftMaterial c marks clockHead
  let xs:=texHierarchyOrdinaryScanMaterial before
  have clockRead : xs (Fin.last p)=.inr false:=by
    simp only [xs,texHierarchyOrdinaryScanMaterial,before,texHierarchyClockedPhysicalLiftMaterial,Fin.lastCases_last,empty]
  have row:=texHierarchyClockedPhysicalTimeoutRowMaterial T answer blank c.state xs clockRead
  exact texHierarchyOrdinaryEchoRetagStepMaterial (texHierarchyClockedPhysicalTableMaterial T answer blank) before (.inr false) row

end TwoTapes.Physical.Preparation
