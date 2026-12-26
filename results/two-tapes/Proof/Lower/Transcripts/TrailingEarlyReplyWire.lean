module

public import StagedAdviceBitWords

@[expose] public section

/-! A wire for the before-first mode: exactly one fixed-width word per tuple. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

def earlyReplyTupleWord {κ : Nat} (tuple : Fin κ → Bool) : BitVec κ :=
  (BitVec.ofBoolListLE (List.ofFn tuple)).cast (by simp)

def earlyReplyPayload {κ ν : Nat} (tuples : Fin ν → Fin κ → Bool) : List Bool :=
  writeWords (List.ofFn (fun rank => earlyReplyTupleWord (tuples rank)))

/-- A true mode flag is reserved here for the before-first description. -/
def earlyReplyDescription {κ ν : Nat} (tuples : Fin ν → Fin κ → Bool) : List Bool :=
  true :: earlyReplyPayload tuples

/-- Strict exact-width reader. The mode bit and tuple payload carry no
leaf advice or logical-store data offsets. -/
def readEarlyReplyDescriptionBit (κ ν : Nat) (bits : List Bool)
    (rank : Fin ν) (store : Fin κ) : Option Bool :=
  match bits with
  | true :: payload => do
    let (rows, tail) ← readWords κ ν payload
    if tail.isEmpty then
      let row ← rows[rank.val]?
      return row.getLsbD store.val
    else none
  | _ => none

theorem early_reply_tuple_word_correct {κ : Nat} (tuple : Fin κ → Bool)
    (store : Fin κ) : (earlyReplyTupleWord tuple).getLsbD store.val = tuple store := by
  calc
    _ = (BitVec.ofBoolListLE (List.ofFn tuple)).getLsbD store.val :=
      BitVec.getLsbD_cast _ _
    _ = (List.ofFn tuple).getD store.val false := BitVec.getLsbD_ofBoolListLE
    _ = _ := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        dite_eq_left store.isLt, Option.getD_some]

/-- No padding, guessed bits or discarded suffix: the payload has κν
bits and the flag adds one, and each rank/store reads its exact bit. -/
theorem early_reply_description_exact_wire {κ ν : Nat} (tuples : Fin ν → Fin κ → Bool) :
    (earlyReplyPayload tuples).length = κ * ν ∧ (earlyReplyDescription tuples).length = κ * ν + 1 ∧
      (∀ (rank : Fin ν) (store : Fin κ),
        readEarlyReplyDescriptionBit κ ν (earlyReplyDescription tuples) rank store =
          some (tuples rank store)) := by
  let rows : List (BitVec κ) := List.ofFn (fun rank => earlyReplyTupleWord (tuples rank))
  have rowsLength : rows.length = ν := List.length_ofFn
  have payload : earlyReplyPayload tuples = writeWords rows := rfl
  have payloadLength : (earlyReplyPayload tuples).length = κ * ν := by
    rw [payload, writeWords_length, rowsLength, Nat.mul_comm]
  have parsed : readWords κ ν (writeWords rows) = some (rows, []) := by
    simpa only [rowsLength, List.append_nil] using (readWords_writeWords rows [])
  refine ⟨payloadLength, ?_, ?_⟩
  · simp only [earlyReplyDescription, List.length_cons, payloadLength]
  · intro rank store
    have row : rows[rank.val]? = some (earlyReplyTupleWord (tuples rank)) := by
      simp only [rows, List.getElem?_ofFn, dite_eq_left rank.isLt]
    simp [readEarlyReplyDescriptionBit, earlyReplyDescription, payload, parsed, row]
    simpa only [BitVec.getLsbD_eq_getElem store.isLt] using
      early_reply_tuple_word_correct (tuples rank) store

end TwoTapes.TrailingInput
