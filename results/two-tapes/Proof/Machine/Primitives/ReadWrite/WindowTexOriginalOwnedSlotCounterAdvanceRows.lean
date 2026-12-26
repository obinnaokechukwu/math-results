module
public import WindowUnarySignedRulerDrive

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Existing B word with a separately writable arithmetic digit. Neither
the position nor the word grants authority to change the protected fields. -/
structure TexSlotCounterLens (b raw : Nat) where
  digit : Fin b → Bool
  put : Fin b → Bool → Fin b
  lo : Fin b → Bool
  hi : Fin b → Bool
  oldWord : Fin b → Fin raw
  digitPut : ∀ y v, digit (put y v)=v
  loPut : ∀ y v, lo (put y v)=lo y
  hiPut : ∀ y v, hi (put y v)=hi y
  oldPut : ∀ y v, oldWord (put y v)=oldWord y

def texSlotCounterCarry (work : Bool) (old : Bool) : Bool := work && old

def texSlotCounterSum (work : Bool) (old : Bool) : Bool := if work then !old else old

/-- Start at the little-endian low digit. Two forward carry states, two
return states, two terminal states. A sits still; each forward step writes
only the existing counter digit. The return is read-only. Last-slot=true
means overflow when starting from zero and incrementing before each slot.
u=0 uses the paper's separately fixed unit branch. -/
def texSlotCounterAdvanceTable {a b raw : Nat} (F : TexSlotCounterLens b raw) : Table 6 a b :=
  fun q x y =>
    if q=0 ∨ q=1 then
      let work := decide (q=0)
      let finished := F.hi y
      let carry := texSlotCounterCarry work (F.digit y)
      let next : Fin 6 := if finished then (if carry then 3 else 2) else (if carry then 0 else 1)
      ⟨next,x,F.put y (texSlotCounterSum work (F.digit y)),.stay,
        if finished then .stay else .right⟩
    else if q=2 ∨ q=3 then
      let finished := F.lo y
      let next : Fin 6 := if finished then (if q=3 then 5 else 4) else q
      ⟨next,x,y,.stay,if finished then .stay else .left⟩
    else ⟨q,x,y,.stay,.stay⟩

theorem texSlotCounterAdvanceForward {a b raw : Nat} (F : TexSlotCounterLens b raw)
    (q : Fin 6) (x : Fin a) (y : Fin b) (forward : q=0 ∨ q=1) :
    let work := decide (q=0)
    let finished := F.hi y
    let carry := texSlotCounterCarry work (F.digit y)
    (texSlotCounterAdvanceTable F q x y : Instruction 6 a b)=
      ⟨if finished then (if carry then 3 else 2) else (if carry then 0 else 1),
        x,F.put y (texSlotCounterSum work (F.digit y)),.stay,if finished then .stay else .right⟩ := by
  unfold texSlotCounterAdvanceTable
  rw [ite_eq_left forward]

theorem texSlotCounterAdvanceReverse {a b raw : Nat} (F : TexSlotCounterLens b raw)
    (q : Fin 6) (x : Fin a) (y : Fin b) (reverse : q=2 ∨ q=3) :
    (texSlotCounterAdvanceTable F q x y : Instruction 6 a b)=
      ⟨if F.lo y then (if q=3 then 5 else 4) else q,x,y,.stay,
        if F.lo y then .stay else .left⟩ := by
  have notForward : ¬(q=0 ∨ q=1) := by
    rcases reverse with h|h
    · rw [h]
      decide
    · rw [h]
      decide
  unfold texSlotCounterAdvanceTable
  rw [ite_eq_right notForward,ite_eq_left reverse]

/-- The carry recurrence is the exact integer conservation law underlying
the n-digit interpreter; an overflow is neither an extra read nor write. -/
theorem texSlotCounterAdvanceConservation (work old : Bool) :
    (if texSlotCounterSum work old then 1 else 0 : Nat) +
        2*(if texSlotCounterCarry work old then 1 else 0) =
    (if work then 1 else 0) + (if old then 1 else 0) := by
  cases work <;> cases old <;> decide

/-- Author the zero payload on an already delimited arithmetic component.
The field's physical endpoint producer and caller's write lease are separate. -/
def texSlotCounterZeroTable {a b raw : Nat} (F : TexSlotCounterLens b raw) : Table 2 a b :=
  fun q x y =>
    if q=0 then ⟨if F.hi y then 1 else 0, x, F.put y false, .stay,
      if F.hi y then .stay else .right⟩
    else ⟨q,x,y,.stay,.stay⟩

theorem texSlotCounterZeroRow {a b raw : Nat} (F : TexSlotCounterLens b raw)
    (x : Fin a) (y : Fin b) :
    (texSlotCounterZeroTable F 0 x y : Instruction 2 a b)=
      ⟨if F.hi y then 1 else 0,x,F.put y false,.stay,
        if F.hi y then .stay else .right⟩ ∧
    F.digit (F.put y false)=false ∧
    F.lo (F.put y false)=F.lo y ∧ F.hi (F.put y false)=F.hi y ∧
    F.oldWord (F.put y false)=F.oldWord y :=
  ⟨rfl,F.digitPut y false,F.loPut y false,F.hiPut y false,F.oldPut y false⟩

end TwoTapes.Physical.Preparation
