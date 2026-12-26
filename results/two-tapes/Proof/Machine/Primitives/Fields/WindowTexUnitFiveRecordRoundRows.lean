module
public import TwoTapes.Physical
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Permanent unit bank state: a phase and five finite record words.
The sum's right point is a distinct single returned mode. No new tape
symbol is allocated; A is always parked and its scanned word echoed. -/
abbrev TexUnitRecordState (b : Nat) := (Fin 10 × (Fin 5 → Fin b)) ⊕ Unit

def texUnitSetRecord {b : Nat} (mem : Fin 5 → Fin b) (i : Fin 5)
    (w : Fin b) : Fin 5 → Fin b := fun j => if j=i then w else mem j

def texUnitReadMode {b q : Nat} (E : TexUnitRecordState b ≃ Fin q)
    (i : Fin 5) (mem : Fin 5 → Fin b) : Fin q :=
  E (.inl (⟨i.val,by omega⟩,mem))

def texUnitWriteMode {b q : Nat} (E : TexUnitRecordState b ≃ Fin q)
    (i : Fin 5) (mem : Fin 5 → Fin b) : Fin q :=
  E (.inl (⟨5+i.val,by omega⟩,mem))

def texUnitReturned {b q : Nat} (E : TexUnitRecordState b ≃ Fin q) : Fin q :=
  E (.inr ())

/-- Read the actual virtual symbols from the center record.  The real
single-round command yields a write symbol and a move for each tape.
Only column 2 changes a symbol; column 1, 2, or 3 receives the new mark.
All other symbols remain in their original, non-recentered coordinates.
The physical setter must preserve the paid non-record fields. -/
def texUnitSingleRoundRecord {b k g : Nat}
    (symbol : Fin b → Fin k → Fin g)
    (putRecord : Fin b → (Fin k → Fin g) → (Fin k → Bool) → Fin b)
    (command : (Fin k → Fin g) → Fin k → Fin g × Motion)
    (center old : Fin b) (column : Fin 5) : Fin b :=
  let action := command (symbol center)
  putRecord old
    (fun j => if column.val=2 then (action j).1 else symbol old j)
    (fun j => decide (column.val = match (action j).2 with
      | .left => 1 | .stay => 2 | .right => 3))

/-- Five real B-read ticks (C through C+4), then five real B-write ticks
(C+4 back through C), with no uncharged reposition or visit to C−1.
The controller value is fixed before the call; only its in-control finite
memory depends on the words it actually reads. -/
def texUnitFiveRecordTable {q a b k g : Nat}
    (E : TexUnitRecordState b ≃ Fin q)
    (symbol : Fin b → Fin k → Fin g)
    (putRecord : Fin b → (Fin k → Fin g) → (Fin k → Bool) → Fin b)
    (command : (Fin k → Fin g) → Fin k → Fin g × Motion) : Table q a b :=
  fun mode x y => match E.symm mode with
  | .inr _ => ⟨mode,x,y,.stay,.stay⟩
  | .inl (phase,mem) =>
    if low : phase.val<5 then
      let next := E (.inl (⟨phase.val+1,by omega⟩,
        texUnitSetRecord mem ⟨phase.val,low⟩ y))
      ⟨next,x,y,.stay,if phase.val=4 then .stay else .right⟩
    else
      let column : Fin 5 := ⟨9-phase.val,by omega⟩
      let next := if endNow : phase.val=9 then texUnitReturned E
        else E (.inl (⟨phase.val+1,by omega⟩,mem))
      ⟨next,x,texUnitSingleRoundRecord symbol putRecord command (mem 2) y column,.stay,
        if phase.val=9 then .stay else .left⟩

/-- Literal terminal write: column zero is updated and the B head
does not pass the owned record interval into the caller opcode. -/
theorem texUnitFiveRecordLastRow {q a b k g : Nat}
    (E : TexUnitRecordState b ≃ Fin q)
    (symbol : Fin b → Fin k → Fin g)
    (putRecord : Fin b → (Fin k → Fin g) → (Fin k → Bool) → Fin b)
    (command : (Fin k → Fin g) → Fin k → Fin g × Motion)
    (mem : Fin 5 → Fin b) (x : Fin a) (y : Fin b) :
    texUnitFiveRecordTable E symbol putRecord command (texUnitWriteMode E 4 mem) x y=
      ⟨texUnitReturned E,x,texUnitSingleRoundRecord symbol putRecord command (mem 2) y 0,.stay,.stay⟩ := by
  unfold texUnitFiveRecordTable texUnitWriteMode
  rw [E.symm_apply_apply]; rfl

/-- The actual slot payload update law, not a supplied post-update tape. -/
theorem texUnitSingleRoundRecordFields {b k g : Nat}
    (symbol : Fin b → Fin k → Fin g) (marked : Fin b → Fin k → Bool)
    (putRecord : Fin b → (Fin k → Fin g) → (Fin k → Bool) → Fin b)
    (lens : ∀ w sy mk i, symbol (putRecord w sy mk) i=sy i ∧
      marked (putRecord w sy mk) i=mk i)
    (command : (Fin k → Fin g) → Fin k → Fin g × Motion)
    (center old : Fin b) (column : Fin 5) (j : Fin k) :
    let action := command (symbol center) j
    let new := texUnitSingleRoundRecord symbol putRecord command center old column
    symbol new j=(if column.val=2 then action.1 else symbol old j) ∧
    marked new j=decide (column.val = match action.2 with
      | .left => 1 | .stay => 2 | .right => 3) := by
  unfold texUnitSingleRoundRecord
  exact lens _ _ _ j

end TwoTapes.Physical.Preparation
