module

public import WindowUnaryRulerPackedCodec
public import WindowUnaryFramePaintCore

@[expose] public section

namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- A physically separate B navigation field. The whole old symbol
is retained as a component, not just payload or an arbitrary
possibly-constant projection. -/
def packedBFieldPainter (a b : Nat) (positive : 0<b) (readLow : Fin a → Bool) :
    UnaryFramePaintCodec (UnitRulerB b) a b where
  lowB := readLow
  lowA y := rulerLowBit (unitRulerBits y)
  highA y := rulerHighBit (unitRulerBits y)
  keepA := unitRulerOld positive
  stampA y lo hi := unitRulerPack positive (unitRulerOld positive y) (rulerTwoBits lo hi)
  wroteLow := by
    intro x lo hi
    rw [(unitRulerPackFields positive (unitRulerOld positive x) (rulerTwoBits lo hi)).2]
    exact (rulerTwoBitsRead lo hi).1
  wroteHigh := by
    intro x lo hi
    rw [(unitRulerPackFields positive (unitRulerOld positive x) (rulerTwoBits lo hi)).2]
    exact (rulerTwoBitsRead lo hi).2
  wroteKeep x lo hi := (unitRulerPackFields positive (unitRulerOld positive x) (rulerTwoBits lo hi)).1

/-- Any existing old read, including original header and consumed
flags, survives a stamp by construction. -/
theorem packedBFieldKeepsOldRead {a b n : Nat} (positive : 0<b) (readLow : Fin a → Bool)
    (oldRead : Fin b → Fin n) (y : Fin (UnitRulerB b)) (l h : Bool) :
    oldRead (unitRulerOld positive ((packedBFieldPainter a b positive readLow).stampA y l h)) =
      oldRead (unitRulerOld positive y) :=
  congrArg oldRead ((packedBFieldPainter a b positive readLow).wroteKeep y l h)

def packedBFieldProject {q a b : Nat} (positive : 0<b)
    (c : Configuration q a (UnitRulerB b)) : Configuration q a b :=
  ⟨c.state,c.tapeA,fun z => unitRulerOld positive (c.tapeB z),c.headA,c.headB⟩

/-- Literal old table over the widened alphabet. Replace only the
old B word on each old B-write; leave the new field tag untouched.
No extra tick or dropped old program data. -/
def packedBFieldLiftTable {q a b : Nat} (T : Table q a b) (positive : 0<b) :
    Table q a (UnitRulerB b) :=
  fun mode x y =>
    let row := T mode x (unitRulerOld positive y)
    ⟨row.state,row.writeA,unitRulerPack positive row.writeB (unitRulerBits y),row.moveA,row.moveB⟩

private theorem packedBFieldOverwrite {b : Nat} (positive : 0<b)
    (w : Int → Fin (UnitRulerB b)) (p : Int) (v : Fin b) :
    (fun z => unitRulerOld positive (overwrite w p (unitRulerPack positive v (unitRulerBits (w p))) z))=
      overwrite (fun z => unitRulerOld positive (w z)) p v := by
  funext z
  by_cases here : z=p
  · subst z
    simp only [overwrite]
    exact (unitRulerPackFields positive v (unitRulerBits (w p))).1
  · simp only [overwrite,ite_eq_right here]

theorem packedBFieldLiftStep {q a b : Nat} (T : Table q a b) (positive : 0<b)
    (c : Configuration q a (UnitRulerB b)) :
    packedBFieldProject positive (step (packedBFieldLiftTable T positive) c)=
      step T (packedBFieldProject positive c) := by
  let row := T c.state (c.tapeA c.headA) (unitRulerOld positive (c.tapeB c.headB))
  change (⟨row.state,overwrite c.tapeA c.headA row.writeA,
    (fun z => unitRulerOld positive
      (overwrite c.tapeB c.headB (unitRulerPack positive row.writeB (unitRulerBits (c.tapeB c.headB))) z)),
    c.headA+row.moveA.delta,c.headB+row.moveB.delta⟩ : Configuration q a b)=
    ⟨row.state,overwrite c.tapeA c.headA row.writeA,
      overwrite (fun z => unitRulerOld positive (c.tapeB z)) c.headB row.writeB,
      c.headA+row.moveA.delta,c.headB+row.moveB.delta⟩
  rw [packedBFieldOverwrite]

theorem packedBFieldLiftRun {q a b : Nat} (T : Table q a b) (positive : 0<b)
    (c : Configuration q a (UnitRulerB b)) (t : Nat) :
    packedBFieldProject positive (run (packedBFieldLiftTable T positive) c t)=
      run T (packedBFieldProject positive c) t := by
  induction t with
  | zero => rfl
  | succ j ih =>
    change packedBFieldProject positive (step (packedBFieldLiftTable T positive)
      (run (packedBFieldLiftTable T positive) c j))=step T (run T (packedBFieldProject positive c) j)
    rw [packedBFieldLiftStep,ih]

/-- Before the new writer runs, all old steps preserve the new
physical channel exactly, at every position. -/
theorem packedBFieldLiftTags {q a b : Nat} (T : Table q a b) (positive : 0<b)
    (c : Configuration q a (UnitRulerB b)) (t : Nat) (z : Int) :
    unitRulerBits ((run (packedBFieldLiftTable T positive) c t).tapeB z)=unitRulerBits (c.tapeB z) := by
  induction t with
  | zero => rfl
  | succ j ih =>
    let x := run (packedBFieldLiftTable T positive) c j
    let row := T x.state (x.tapeA x.headA) (unitRulerOld positive (x.tapeB x.headB))
    change unitRulerBits (overwrite x.tapeB x.headB
      (unitRulerPack positive row.writeB (unitRulerBits (x.tapeB x.headB))) z)=_
    by_cases here : z=x.headB
    · subst z
      rw [show overwrite x.tapeB x.headB (unitRulerPack positive row.writeB (unitRulerBits (x.tapeB x.headB))) x.headB=
          unitRulerPack positive row.writeB (unitRulerBits (x.tapeB x.headB)) by simp [overwrite],
        (unitRulerPackFields positive row.writeB (unitRulerBits (x.tapeB x.headB))).2]
      exact ih
    · simp only [overwrite,ite_eq_right here]
      exact ih

end TwoTapes.Physical.Preparation
