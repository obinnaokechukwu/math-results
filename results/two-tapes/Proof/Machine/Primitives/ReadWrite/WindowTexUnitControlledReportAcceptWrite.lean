module
public import WindowTexUnitFiveRecordReplay
public import WindowTexUnitReceivedRoundReportBoundary

@[expose] public section
namespace TwoTapes.Physical.Preparation

abbrev TexUnitExternalCommand (k g : Nat) := Fin k → Fin g × Motion

inductive TexUnitPortPhase (k g : Nat) where
  | reading | reportDue | commandDue
  | writing (accepted : TexUnitExternalCommand k g)

structure TexUnitPortConfig (q a b v k g : Nat) where
  physical : Configuration q a b
  virtualControl : Fin v
  phase : TexUnitPortPhase k g

/-- Logical port events do not silently become hardware head moves.
An accepted command is the external input label, not a value computed
from the current center or carried in the initial physical seed. -/
inductive TexUnitPortEvent (k g : Nat) where
  | tick | report | accept (cmd : TexUnitExternalCommand k g)

inductive TexUnitPortObservation (k g : Nat) where
  | physicalTick
  | emitted (scan : Fin k → Fin g)
  | accepted (cmd : TexUnitExternalCommand k g)

def texUnitPortPhysicalCost {k g : Nat} : TexUnitPortObservation k g → Nat
  | .physicalTick => 1
  | .emitted _ | .accepted _ => 0

def texUnitPortReports {k g : Nat} (trace : List (TexUnitPortObservation k g)) :
    List (Fin k → Fin g) :=
  trace.filterMap (fun e => match e with | .emitted scan => some scan | _ => none)

/-- Decode a report exactly at physical read-done phase 5. No B-word
re-read is needed and the external command is not an argument. -/
def texUnitPortReadyMemory {q b : Nat} (E : TexUnitRecordState b ≃ Fin q)
    (mode : Fin q) : Option (Fin 5 → Fin b) :=
  match E.symm mode with
  | .inr _ => none
  | .inl (stage,mem) => if stage.val=5 then some mem else none

theorem texUnitPortReadyMemoryFive {q b : Nat} (E : TexUnitRecordState b ≃ Fin q)
    (mem : Fin 5 → Fin b) :
    texUnitPortReadyMemory E (texUnitWriteMode E 0 mem)=some mem := by
  unfold texUnitPortReadyMemory texUnitWriteMode
  rw [E.symm_apply_apply]
  rfl

/-- Smallest local external-machine interface at the unit boundary.
Only a physical tick invokes a physical row. A report and subsequent
external input are visible as distinct labeled steps with identical
physical configuration and preserved virtual control. For the read
branch a fixed default is used only to instantiate a table; the actual
read rows never evaluate it. -/
def texUnitControlledStep {q a b v k g : Nat}
    (E : TexUnitRecordState b ≃ Fin q) (symbol : Fin b → Fin k → Fin g)
    (putRecord : Fin b → (Fin k → Fin g) → (Fin k → Bool) → Fin b)
    (unusedOnReads : TexUnitExternalCommand k g)
    (c : TexUnitPortConfig q a b v k g) (e : TexUnitPortEvent k g) :
    Option (TexUnitPortObservation k g × TexUnitPortConfig q a b v k g) :=
  match c.phase,e with
  | .reading,.tick =>
    match E.symm c.physical.state with
    | .inr _ => none
    | .inl (stage,_) =>
      if stage.val<5 then
        let w := step (texUnitFiveRecordTable E symbol putRecord (fun _ => unusedOnReads)) c.physical
        some (.physicalTick,⟨w,c.virtualControl,if stage.val=4 then .reportDue else .reading⟩)
      else none
  | .reportDue,.report =>
    match texUnitPortReadyMemory E c.physical.state with
    | none => none
    | some mem => some (.emitted (texUnitEnteredReport symbol mem),
        ⟨c.physical,c.virtualControl,.commandDue⟩)
  | .commandDue,.accept cmd =>
    match texUnitPortReadyMemory E c.physical.state with
    | none => none
    | some _ => some (.accepted cmd,⟨c.physical,c.virtualControl,.writing cmd⟩)
  | .writing cmd,.tick =>
    match E.symm c.physical.state with
    | .inr _ => none
    | .inl (stage,_) =>
      if 5≤stage.val then
        let w := step (texUnitFiveRecordTable E symbol putRecord (fun _ => cmd)) c.physical
        some (.physicalTick,⟨w,c.virtualControl,.writing cmd⟩)
      else none
  | _,_ => none

/-- The actual five-read bank replay determines report-done memory;
the old virtual control and both physical tapes are preserved at the
report and command port. The first write tick invokes exactly the
bank row selected by the externally accepted command. -/
theorem texUnitControlledReportAcceptWrite {q a b v k g : Nat}
    (E : TexUnitRecordState b ≃ Fin q) (symbol : Fin b → Fin k → Fin g)
    (putRecord : Fin b → (Fin k → Fin g) → (Fin k → Bool) → Fin b)
    (dummy : TexUnitExternalCommand k g)
    (seed : Configuration q a b) (ctrl : Fin v) (initial : Fin 5 → Fin b)
    (entry : seed.state=texUnitReadMode E 0 initial)
    (received : TexUnitExternalCommand k g) :
    let readBank := texUnitFiveRecordTable (a:=a) E symbol putRecord (fun _ => dummy)
    let x := run readBank seed 5
    let actual := fun i : Fin 5 => seed.tapeB (seed.headB+Int.ofNat i.val)
    let stepPort := texUnitControlledStep E symbol putRecord dummy
    let rd : TexUnitPortConfig q a b v k g := ⟨x,ctrl,.reportDue⟩
    let wait : TexUnitPortConfig q a b v k g := ⟨x,ctrl,.commandDue⟩
    let wr : TexUnitPortConfig q a b v k g := ⟨x,ctrl,.writing received⟩
    (stepPort rd (.accept received)=none) ∧
    (stepPort rd .report=some (.emitted (symbol (actual 2)),wait)) ∧
    (stepPort wait (.accept received)=some (.accepted received,wr)) ∧
    stepPort wr .tick=some (.physicalTick,
      ⟨step (texUnitFiveRecordTable E symbol putRecord (fun _ => received)) x,
        ctrl,.writing received⟩) := by
  intro readBank x actual stepPort rd wait wr
  have read := (texUnitFiveRecordReplay E symbol putRecord (fun _ => dummy)
    seed initial entry).1 5 (Nat.le_refl _)
  have full : texUnitReadMemory 5 initial actual=actual := by
    funext i
    exact ite_eq_left i.isLt
  have phase : x.state=texUnitWriteMode E 0 actual := by
    have row := congrArg (fun y : Configuration q a b => y.state) read
    change x.state=E (.inl (⟨5,by decide⟩,texUnitReadMemory 5 initial actual)) at row
    rw [full] at row
    exact row
  have mem : texUnitPortReadyMemory E x.state=some actual :=
    (congrArg (texUnitPortReadyMemory E) phase).trans (texUnitPortReadyMemoryFive E actual)
  refine ⟨rfl,?_,?_,?_⟩
  · unfold stepPort rd texUnitControlledStep
    dsimp only
    rw [mem]; rfl
  · unfold stepPort wait texUnitControlledStep
    dsimp only
    rw [mem]
  · unfold stepPort wr texUnitControlledStep
    dsimp only
    rw [phase]
    unfold texUnitWriteMode
    rw [E.symm_apply_apply]
    rfl

end TwoTapes.Physical.Preparation
