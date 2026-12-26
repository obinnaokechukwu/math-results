module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.Ring.Int

@[expose] public section

/-! A native one-head-per-tape configuration, instructions and counted
finite execution. This file defines the machine; it does not implement the
manuscript's scan or recursive controller. -/
namespace TwoTapes.Physical

inductive Motion
  | left | stay | right
  deriving DecidableEq

def Motion.delta : Motion → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

structure Configuration (states alphabetA alphabetB : ℕ) where
  state : Fin states
  tapeA : ℤ → Fin alphabetA
  tapeB : ℤ → Fin alphabetB
  headA : ℤ
  headB : ℤ

structure Instruction (states alphabetA alphabetB : ℕ) where
  state : Fin states
  writeA : Fin alphabetA
  writeB : Fin alphabetB
  moveA : Motion
  moveB : Motion

/-- The transition table receives exactly finite control and two scanned
symbols. It cannot query positions or either full tape. -/
abbrev Table (states alphabetA alphabetB : ℕ) :=
  Fin states → Fin alphabetA → Fin alphabetB → Instruction states alphabetA alphabetB

def overwrite {α : Type*} (tape : ℤ → α) (head : ℤ) (symbol : α) : ℤ → α :=
  fun address => if address = head then symbol else tape address

def step (table : Table s a b) (before : Configuration s a b) : Configuration s a b :=
  let i := table before.state (before.tapeA before.headA) (before.tapeB before.headB)
  ⟨i.state, overwrite before.tapeA before.headA i.writeA,
    overwrite before.tapeB before.headB i.writeB,
    before.headA + i.moveA.delta, before.headB + i.moveB.delta⟩

theorem step_write_local (table : Table s a b) (before : Configuration s a b)
    (x y : ℤ) (hx : x ≠ before.headA) (hy : y ≠ before.headB) :
    (step table before).tapeA x = before.tapeA x ∧
    (step table before).tapeB y = before.tapeB y := by
  simp [step, overwrite, hx, hy]

def run (table : Table s a b) (initial : Configuration s a b) : ℕ → Configuration s a b
  | 0 => initial
  | n+1 => step table (run table initial n)

/-- A location on A and a location on B are distinct even at the
same coordinate. Include both initial head cells. -/
def visited (table : Table s a b) (initial : Configuration s a b) :
    ℕ → Finset (ℤ ⊕ ℤ)
  | 0 => {Sum.inl initial.headA, Sum.inr initial.headB}
  | n+1 =>
    insert (Sum.inl (run table initial (n+1)).headA)
      (insert (Sum.inr (run table initial (n+1)).headB) (visited table initial n))

theorem visited_succ_mono (table : Table s a b) (initial : Configuration s a b) (n : ℕ) :
    visited table initial n ⊆ visited table initial (n+1) := by
  intro x hx
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)

end TwoTapes.Physical
