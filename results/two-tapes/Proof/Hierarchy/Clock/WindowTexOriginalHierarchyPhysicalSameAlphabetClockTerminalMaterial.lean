module
public import WindowTexOriginalHierarchyPhysicalSameAlphabetClockRowsMaterial
public import WindowTexOriginalHierarchyPhysicalClockTerminalMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- A stationary echo row only changes ordinary finite control; its
actual physical work tape and heads are unchanged at every address. -/
def texHierarchySameAlphabetClockedPhysicalFinishMaterial {p : Nat} {Q : Type}
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q (Option Bool)) (marks : Int→Option Bool)
    (clockHead : Int) (verdict : Bool):
    TexHierarchyOrdinaryConfigurationMaterial (p+1) (Q⊕Bool) (Option Bool):=
  {texHierarchySameAlphabetClockedPhysicalLiftMaterial c marks clockHead with state:=.inr verdict}

/-- A valid decided interpreter under a live clock mark takes one
actual final stationary physical row, preserving all interpreter
and unary clock tape cells. -/
theorem texHierarchySameAlphabetClockedPhysicalDecisionStepMaterial {p : Nat} {Q : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q (Option Bool)) (answer : Q→Option Bool)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q (Option Bool)) (marks : Int→Option Bool) (clockHead : Int)
    (b : Bool) (mark : marks clockHead=some true) (decided : answer c.state=some b):
    texHierarchyOrdinaryStepMaterial (texHierarchySameAlphabetClockedPhysicalTableMaterial T answer)
      (texHierarchySameAlphabetClockedPhysicalLiftMaterial c marks clockHead)=
    texHierarchySameAlphabetClockedPhysicalFinishMaterial c marks clockHead (!b) :=by
  let before:=texHierarchySameAlphabetClockedPhysicalLiftMaterial c marks clockHead
  let xs:=texHierarchyOrdinaryScanMaterial before
  have clockRead : xs (Fin.last p)=some true:=by
    simp only [xs,texHierarchyOrdinaryScanMaterial,before,texHierarchySameAlphabetClockedPhysicalLiftMaterial,Fin.lastCases_last,mark]
  have row:=texHierarchySameAlphabetClockedPhysicalDecisionRowMaterial T answer c.state xs b clockRead decided
  exact texHierarchyOrdinaryEchoRetagStepMaterial (texHierarchySameAlphabetClockedPhysicalTableMaterial T answer) before (.inr (!b)) row

/-- At an exhausted clock, one actual final stationary row rejects
and does not execute the old interpreter's next instruction. -/
theorem texHierarchySameAlphabetClockedPhysicalTimeoutStepMaterial {p : Nat} {Q : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q (Option Bool)) (answer : Q→Option Bool)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q (Option Bool)) (marks : Int→Option Bool) (clockHead : Int)
    (empty : marks clockHead=some false):
    texHierarchyOrdinaryStepMaterial (texHierarchySameAlphabetClockedPhysicalTableMaterial T answer)
      (texHierarchySameAlphabetClockedPhysicalLiftMaterial c marks clockHead)=
    texHierarchySameAlphabetClockedPhysicalFinishMaterial c marks clockHead false :=by
  let before:=texHierarchySameAlphabetClockedPhysicalLiftMaterial c marks clockHead
  let xs:=texHierarchyOrdinaryScanMaterial before
  have clockRead : xs (Fin.last p)=some false:=by
    simp only [xs,texHierarchyOrdinaryScanMaterial,before,texHierarchySameAlphabetClockedPhysicalLiftMaterial,Fin.lastCases_last,empty]
  have row:=texHierarchySameAlphabetClockedPhysicalTimeoutRowMaterial T answer c.state xs clockRead
  exact texHierarchyOrdinaryEchoRetagStepMaterial (texHierarchySameAlphabetClockedPhysicalTableMaterial T answer) before (.inr false) row

end TwoTapes.Physical.Preparation
