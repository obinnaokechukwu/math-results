module

public import StagedAdviceBitWords
public import TrailingOriginalSelectedWholeError

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- The four literal commands of the actual binary store alphabet,
not a fresh newly consulted command or a copy of the old tag. -/
def trailingOriginalStoreCode (x : StoreOp) : BitVec 2 :=
  match x with
  | .test => 0
  | .pop => 1
  | .push false => 2
  | .push true => 3

def trailingOriginalReadStoreCode (bits : BitVec 2) : StoreOp :=
  match bits.toNat with
  | 0 => .test
  | 1 => .pop
  | 2 => .push false
  | _ => .push true

theorem trailing_original_store_code_roundtrip (x : StoreOp) :
    trailingOriginalReadStoreCode (trailingOriginalStoreCode x) = x := by
  cases x with
  | test => rfl
  | pop => rfl
  | push bit => cases bit <;> rfl

/-- One presence bit, then exactly two bits per original logical
store if the inherited command is present. The vanished old input
position is neither read nor emitted by this wire. -/
def trailingOriginalWriteOldCommand {κ : Nat} (old : Option (StoreTuple κ)) : List Bool :=
  match old with
  | none => [false]
  | some cmd => true :: writeWords (List.ofFn fun i => trailingOriginalStoreCode (cmd i))

def trailingOriginalReadOldCommand (κ : Nat) (bits : List Bool) :
    Option (Option (StoreTuple κ) × List Bool) :=
  match bits with
  | [] => none
  | false :: tail => some (none, tail)
  | true :: tail => do
      let (words, rest) ← readWords 2 κ tail
      if h : words.length = κ then
        some (some (fun i => trailingOriginalReadStoreCode
          (words[i.val]'(by rw [h]; exact i.isLt))), rest)
      else none

theorem trailing_original_old_command_wire_length {κ : Nat} (old : Option (StoreTuple κ)) :
    (trailingOriginalWriteOldCommand old).length ≤ 1 + 2 * κ := by
  cases old with
  | none => simp [trailingOriginalWriteOldCommand]
  | some cmd =>
    simp only [trailingOriginalWriteOldCommand, List.length_cons, writeWords_length, List.length_ofFn]
    omega

theorem trailing_original_old_command_wire_roundtrip {κ : Nat}
    (old : Option (StoreTuple κ)) (tail : List Bool) :
    trailingOriginalReadOldCommand κ (trailingOriginalWriteOldCommand old ++ tail) = some (old, tail) := by
  cases old with
  | none => rfl
  | some cmd =>
    let fields := List.ofFn (fun i : Fin κ => trailingOriginalStoreCode (cmd i))
    have count : fields.length = κ := List.length_ofFn
    have parsed := readWords_writeWords fields tail
    rw [count] at parsed
    change (do
      let (words, rest) ← readWords 2 κ (writeWords fields ++ tail)
      if h : words.length = κ then
        some (some (fun i : Fin κ => trailingOriginalReadStoreCode
          (words[i.val]'(by rw [h]; exact i.isLt))), rest)
      else none) = some (some cmd, tail)
    rw [parsed]
    change (if h : fields.length = κ then
      some (some (fun i : Fin κ => trailingOriginalReadStoreCode
        (fields[i.val]'(by rw [h]; exact i.isLt))), tail)
      else none) = some (some cmd, tail)
    rw [dite_eq_left count]
    apply congrArg some
    refine Prod.ext (congrArg some ?_) rfl
    funext i
    have fromField : fields[i.val]'(by rw [count]; exact i.isLt) = trailingOriginalStoreCode (cmd i) :=
      List.getElem_ofFn _
    rw [fromField, trailing_original_store_code_roundtrip]

end TwoTapes.TrailingInput
