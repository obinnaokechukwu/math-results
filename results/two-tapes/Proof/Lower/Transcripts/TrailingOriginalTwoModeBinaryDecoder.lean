module

public import TrailingEarlyCoreDecoder
public import TrailingOriginalLateBinaryDecoder

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.DecoderWindowCore

/-- One raw decoder for the original uniform finite window-list theorem.
Its fixed choice contains the actual machine, one fixed original coin
table, public horizon/geometry and finite alphabet readers. It does not
contain a parent, child, any word, any label assignment, or a time
cutoff from that run. The literal first description bit chooses modes. -/
noncomputable def trailingOriginalTwoModeBinaryDecoder
    {p κ c β : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (S N T q D leaves : Nat) (readControl : BitVec c → Option Q) (readSymbol : BitVec β → Option Sym) :
    Decoder κ :=
  fun m i description advice =>
    match description with
    | true :: _ => beforeQueryCoreDecoder (S + 2) q m i description advice
    | false :: _ => trailingOriginalLateBinaryDecoder M coins S N T q D leaves readControl readSymbol
        m i description advice
    | [] => none

theorem trailing_original_two_mode_literal_before_match
    {p κ c β : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (S N T q D leaves m : Nat) (readControl : BitVec c → Option Q) (readSymbol : BitVec β → Option Sym)
    (i : Fin κ) (tuples : Fin (m / 64) → Fin κ → Bool)
    (descCap adviceCap errorCap : Nat) (word : List Bool) (start : Nat) :
    coreMatchesWindow (trailingOriginalTwoModeBinaryDecoder M coins S N T q D leaves readControl readSymbol)
      m i (earlyReplyDescription tuples) descCap adviceCap errorCap word start ↔
    coreMatchesWindow (beforeQueryCoreDecoder (S + 2) q)
      m i (earlyReplyDescription tuples) descCap adviceCap errorCap word start := by
  rfl

theorem trailing_original_two_mode_literal_after_match
    {p κ c β : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (S N T q D leaves m : Nat) (readControl : BitVec c → Option Q) (readSymbol : BitVec β → Option Sym)
    (i : Fin κ) (symbolCode : Sym → BitVec β) (frame : Fin p → Fin (3 * (D * m) + 1) → Sym)
    (descCap adviceCap errorCap : Nat) (word : List Bool) (start : Nat) :
    coreMatchesWindow (trailingOriginalTwoModeBinaryDecoder M coins S N T q D leaves readControl readSymbol)
      m i (trailingOriginalWriteLateFrame symbolCode frame) descCap adviceCap errorCap word start ↔
    coreMatchesWindow (trailingOriginalLateBinaryDecoder M coins S N T q D leaves readControl readSymbol)
      m i (trailingOriginalWriteLateFrame symbolCode frame) descCap adviceCap errorCap word start := by
  rfl

end TwoTapes.TrailingInput
