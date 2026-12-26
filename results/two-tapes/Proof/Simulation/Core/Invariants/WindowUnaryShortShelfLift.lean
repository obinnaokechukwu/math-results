module

public import WindowUnaryShortShelfRepack
public import WindowUnaryBFieldProtectedLift

@[expose] public section

namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact double packed lift of a submitted old table: another B
alphabet, but the same finite control, heads, read choices and
clock. The two reserved short digits are never changed by an old
row. -/
def unaryShortShelfLiftTable {q a b : Nat} (old : Table q a b) (word : 0<b) :
    Table q a (UnaryShortShelfB b) :=
  packedBFieldLiftTable (packedBFieldLiftTable old word) (unaryShortShelfInnerPositive b word)

def unaryShortShelfProject {q a b : Nat} (word : 0<b)
    (c : Configuration q a (UnaryShortShelfB b)) : Configuration q a b :=
  packedBFieldProject word (packedBFieldProject (unaryShortShelfInnerPositive b word) c)

theorem unaryShortShelfLiftTrace {q a b : Nat} (old : Table q a b) (word : 0<b)
    (c : Configuration q a (UnaryShortShelfB b)) (t : Nat) :
    let x := run (unaryShortShelfLiftTable old word) c t
    unaryShortShelfProject word x=run old (unaryShortShelfProject word c) t ∧
    (∀ z : Int, unitRulerBits (unaryShortShelfInner word (x.tapeB z))=
      unitRulerBits (unaryShortShelfInner word (c.tapeB z))) ∧
    (∀ z : Int, unitRulerBits (x.tapeB z)=unitRulerBits (c.tapeB z)) := by
  intro x
  let P := unaryShortShelfInnerPositive b word
  let mid := packedBFieldLiftTable old word
  let source := packedBFieldProject P c
  have outer : packedBFieldProject P x=run mid source t :=
    packedBFieldLiftRun mid P c t
  have inner : packedBFieldProject word (run mid source t)=run old (unaryShortShelfProject word c) t :=
    packedBFieldLiftRun old word source t
  refine ⟨(congrArg (packedBFieldProject word) outer).trans inner,?_,?_⟩
  · intro z
    have eq := congrArg (fun s : Configuration q a (UnitRulerB b) => unitRulerBits (s.tapeB z)) outer
    exact eq.trans (packedBFieldLiftTags old word source t z)
  · intro z
    exact packedBFieldLiftTags mid P c t z

/-- A physical raw B change in either lifted bank implies an actual
change of the old raw B cell. This transfers the old bank's exact
write footprint, not only a logical keep-field equality. -/
theorem unaryShortShelfLiftChanged {q a b : Nat} (old : Table q a b) (word : 0<b)
    (c : Configuration q a (UnaryShortShelfB b)) (t : Nat) (z : Int)
    (changed : (run (unaryShortShelfLiftTable old word) c t).tapeB z≠c.tapeB z) :
    (run old (unaryShortShelfProject word c) t).tapeB z≠(unaryShortShelfProject word c).tapeB z := by
  let x := run (unaryShortShelfLiftTable old word) c t
  obtain ⟨project,work,ends⟩ := unaryShortShelfLiftTrace old word c t
  intro raw
  have oldAt := congrArg (fun s : Configuration q a b => s.tapeB z) project
  have observed : unaryShortShelfOld word (x.tapeB z)=unaryShortShelfOld word (c.tapeB z) :=
    oldAt.trans raw
  exact changed (unaryShortShelfRawEq word _ _ observed (work z) (ends z))

end TwoTapes.Physical.Preparation
