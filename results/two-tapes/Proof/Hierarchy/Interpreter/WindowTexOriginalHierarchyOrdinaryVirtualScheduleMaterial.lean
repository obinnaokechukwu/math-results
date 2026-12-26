module
public import WindowTexOriginalHierarchyOrdinaryPhysicalRowsMaterial
public import WindowTexOriginalHierarchyPrimitiveClockMaterial
public import WindowTexOriginalHierarchyPhysicalClockTerminalMaterial
public import WindowTexActualVirtualRecordAndRoundMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder TwoTapes.TrailingInput

/-- Ordinary finite-control decider tape data as the literal native
online virtual record. No finite control is stored in virtual cells;
its transition is calculated from the pre-move report. -/
def texHierarchyOrdinaryVirtualRecordMaterial {k g : Nat} {Q : Type}
    (c : TexHierarchyOrdinaryConfigurationMaterial k Q (Fin g)):TexActualVirtualRecordMaterial k g:=
  ⟨fun j z=>c.tape (j,z),c.heads⟩

def texHierarchyOrdinaryParallelActionMaterial {k g : Nat} {Q : Type}
    (row : TexHierarchyOrdinaryInstructionMaterial k Q (Fin g)):OriginalPaperParallelAction k (Fin g):=
  fun j=>(row.write j,row.move j)

theorem texHierarchyOrdinaryVirtualPreReportMaterial {k g : Nat} {Q : Type}
    (c : TexHierarchyOrdinaryConfigurationMaterial k Q (Fin g)):
    texActualVirtualPreReport (texHierarchyOrdinaryVirtualRecordMaterial c)=texHierarchyOrdinaryScanMaterial c :=rfl

/-- One true ordinary multitape work instruction gives precisely
the native online virtual write/move round, with the same pre-report
and same tape contents/head positions at the next boundary. -/
theorem texHierarchyOrdinaryVirtualRoundMaterial {k g : Nat} {Q : Type}
    (T : TexHierarchyOrdinaryTableMaterial k Q (Fin g)) (c : TexHierarchyOrdinaryConfigurationMaterial k Q (Fin g)):
    texActualVirtualRound (texHierarchyOrdinaryVirtualRecordMaterial c)
      (texHierarchyOrdinaryParallelActionMaterial (T c.state (texActualVirtualPreReport (texHierarchyOrdinaryVirtualRecordMaterial c))))=
      texHierarchyOrdinaryVirtualRecordMaterial (texHierarchyOrdinaryStepMaterial T c) :=rfl

/-- After a halted ordinary state the virtual commands may be
stationary echo rounds; this is a literal finite row rule, not
padding by fictitious commands that change the computation. -/
def texHierarchyStationaryExtendedTableMaterial {p : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym) (answer : Q→Option Bool):
    TexHierarchyOrdinaryTableMaterial p Q Sym :=
  fun q xs=>match answer q with
    | none=>T q xs
    | some _=>⟨q,xs,fun _=>.stay⟩

theorem texHierarchyStationaryExtendedStepMaterial {p : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym) (answer : Q→Option Bool)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym) (b : Bool)
    (halted : answer c.state=some b):
    texHierarchyOrdinaryStepMaterial (texHierarchyStationaryExtendedTableMaterial T answer) c=c :=by
  have row : texHierarchyStationaryExtendedTableMaterial T answer c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨c.state,texHierarchyOrdinaryScanMaterial c,fun _=>.stay⟩:=by
    simp only [texHierarchyStationaryExtendedTableMaterial,halted]
  exact texHierarchyOrdinaryEchoRetagStepMaterial (texHierarchyStationaryExtendedTableMaterial T answer) c c.state row

theorem texHierarchyPrimitiveRunLastStepMaterial {X : Type} (step : X→X) (date : Nat) (c : X):
    texHierarchyPrimitiveRunMaterial step (date+1) c=step (texHierarchyPrimitiveRunMaterial step date c) :=by
  induction date generalizing c with
  | zero=>rfl
  | succ date ih=>exact ih (step c)

/-- Mathematical command schedule of one fixed ordinary machine and
ordinary input configuration. The command at a round is obtained
from its own scanned symbols and actual finite-state transition.
This schedule is a proof witness only; it is not an auxiliary
external stream to the ordinary compiled simulator. -/
def texHierarchyOrdinaryVirtualScheduleMaterial {k g : Nat} {Q : Type}
    (T : TexHierarchyOrdinaryTableMaterial k Q (Fin g)) (initial : TexHierarchyOrdinaryConfigurationMaterial k Q (Fin g)):
    CommandSchedule (OriginalPaperParallelAction k (Fin g)):=
  fun date=>
    let c:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) date initial
    some (texHierarchyOrdinaryParallelActionMaterial (T c.state (texHierarchyOrdinaryScanMaterial c)))

/-- Correct chronological pre-reports of the ordinary computation. -/
def texHierarchyOrdinaryReportHistoryMaterial {k g : Nat} {Q : Type}
    (T : TexHierarchyOrdinaryTableMaterial k Q (Fin g)) (initial : TexHierarchyOrdinaryConfigurationMaterial k Q (Fin g)):
    Nat→Nat→List (Fin k→Fin g)
  | 0,_=>[]
  | n+1,date=>texHierarchyOrdinaryScanMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) date initial)::
        texHierarchyOrdinaryReportHistoryMaterial T initial n (date+1)

/-- The exact native virtual run on this reference schedule equals
the actual ordinary machine's measured tape record after the same
number of rounds, with exactly the ordinary pre-report history.
It is valid from every date, not just the original cold input. -/
theorem texHierarchyOrdinaryVirtualScheduleRunMaterial {k g : Nat} {Q : Type}
    (T : TexHierarchyOrdinaryTableMaterial k Q (Fin g)) (initial : TexHierarchyOrdinaryConfigurationMaterial k Q (Fin g))
    (n date : Nat):
    texActualVirtualRun (texHierarchyOrdinaryVirtualScheduleMaterial T initial) n date
      (texHierarchyOrdinaryVirtualRecordMaterial (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) date initial))=
    some (texHierarchyOrdinaryVirtualRecordMaterial (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (date+n) initial),
      texHierarchyOrdinaryReportHistoryMaterial T initial n date) :=by
  induction n generalizing date with
  | zero=>simp only [texActualVirtualRun,Nat.add_zero,texHierarchyOrdinaryReportHistoryMaterial]
  | succ n ih=>
    let c:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) date initial
    let cmd:=texHierarchyOrdinaryParallelActionMaterial (T c.state (texHierarchyOrdinaryScanMaterial c))
    have present : texHierarchyOrdinaryVirtualScheduleMaterial T initial date=some cmd:=rfl
    have round : texActualVirtualRound (texHierarchyOrdinaryVirtualRecordMaterial c) cmd=
        texHierarchyOrdinaryVirtualRecordMaterial
          (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (date+1) initial):=by
      rw [texHierarchyPrimitiveRunLastStepMaterial]
      exact texHierarchyOrdinaryVirtualRoundMaterial T c
    have sum : date+(n+1)=date+1+n:=by omega
    simp only [texActualVirtualRun,present]
    change (texActualVirtualRun (texHierarchyOrdinaryVirtualScheduleMaterial T initial) n (date+1)
      (texActualVirtualRound (texHierarchyOrdinaryVirtualRecordMaterial c) cmd)).map
        (fun (last,rows)=>(last,texActualVirtualPreReport (texHierarchyOrdinaryVirtualRecordMaterial c)::rows))=_
    rw [round,ih (date+1),sum]
    rfl

end TwoTapes.Physical.Preparation
