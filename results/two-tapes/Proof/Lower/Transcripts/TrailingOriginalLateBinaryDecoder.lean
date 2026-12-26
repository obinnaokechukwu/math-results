module

public import TrailingOriginalLateAdviceWire
public import TrailingOriginalCappedAfterFirstFiniteRelativeDecoder
public import TrailingOriginalLateRelativeSelectedGuess

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.DecoderWindowCore

/-- One original late-mode decoder is fixed by the real machine, fixed
coin table and public horizon/scale. Its arguments are exactly m, the
logical store, binary parent description and binary finite advice.
In particular no parent, input strings, label tree, original cap, or
hidden absolute output ordinal is captured; lo comes from the bits. -/
noncomputable def trailingOriginalLateBinaryDecoder {p κ c β : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (S N T q D leaves : Nat) (readControl : BitVec c → Option Q)
    (readSymbol : BitVec β → Option Sym) : Decoder κ :=
  fun m i description advice =>
    let radius := D * m
    let leaf := 4 * q
    let outRows := m / leaf
    (trailingOriginalReadLateFrame p (3 * radius + 1) readSymbol description).bind fun frame =>
      (trailingOriginalReadLateAdvice p κ N T leaf leaves radius outRows (S + 2)
        readControl readSymbol advice).bind fun parsed =>
        match parsed.2 with
        | _ :: _ => none
        | [] =>
          let payload := parsed.1
          (trailingOriginalFiniteAfterFirstChild M coins N T leaf leaves radius
            payload.geometry.lo.val m frame (trailingOriginalEndpointPatchMask payload.geometry.intervals)
            payload.patch payload.control payload.geometry.heads payload.geometry.cursor payload.old payload.input).bind fun run =>
            trailingOriginalLateRelativeSelectedGuess m q payload.geometry.lo.val outRows payload.output run.2 i


/-- Exact acceptance on the real typed replay/selected payload, using
the same original finite run and only the bits that were serialized. -/
theorem trailing_original_late_binary_decoder_exact
    {p κ c β : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (S N T q D leaves m : Nat)
    (controlCode : Q → BitVec c) (symbolCode : Sym → BitVec β)
    (readControl : BitVec c → Option Q) (readSymbol : BitVec β → Option Sym)
    (controlInverse : ∀ x, readControl (controlCode x) = some x)
    (symbolInverse : ∀ x, readSymbol (symbolCode x) = some x)
    (frame : Fin p → Fin (3 * (D * m) + 1) → Sym)
    (a : TrailingOriginalLateWireAdvice p κ N T (4 * q) leaves (D * m) (m / (4 * q)) Q Sym)
    (loFits : a.geometry.lo.val < 2 ^ (S + 2)) (cursorFits : a.geometry.cursor.val < 2 ^ (S + 2))
    (headsFit : ∀ i, (a.geometry.heads i).val < 2 ^ (S + 2))
    (endsFit : ∀ i, (a.geometry.intervals i).low.val < 2 ^ (S + 2) ∧
      (a.geometry.intervals i).high.val < 2 ^ (S + 2))
    (inputFits : ∀ r i, a.input r i < 2 ^ (S + 2))
    (outputFits : ∀ r i, a.output r i < 2 ^ (S + 2))
    {decoded : TrailingState p Q Sym (StoreTuple κ)}
    {replay : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))}
    (decodedRun : trailingOriginalFiniteAfterFirstChild M coins N T (4 * q) leaves (D * m)
      a.geometry.lo.val m frame (trailingOriginalEndpointPatchMask a.geometry.intervals)
      a.patch a.control a.geometry.heads a.geometry.cursor a.old a.input = some (decoded, replay))
    (i : Fin κ) (guess : Guess (m / 16) (m / 64))
    (selected : trailingOriginalLateRelativeSelectedGuess m q a.geometry.lo.val (m / (4 * q))
      a.output replay i = some guess) :
    trailingOriginalLateBinaryDecoder M coins S N T q D leaves readControl readSymbol
      m i (trailingOriginalWriteLateFrame symbolCode frame)
      (trailingOriginalWriteLateAdvice (S + 2) controlCode symbolCode a) = some guess := by
  have frameRead := trailing_original_late_frame_wire_roundtrip symbolCode readSymbol symbolInverse frame
  have adviceRead : trailingOriginalReadLateAdvice p κ N T (4 * q) leaves (D * m) (m / (4 * q))
      (S + 2) readControl readSymbol (trailingOriginalWriteLateAdvice (S + 2) controlCode symbolCode a) =
      some (a, []) := by
    simpa only [List.append_nil] using trailing_original_late_advice_wire_roundtrip
      (S + 2) controlCode symbolCode readControl readSymbol controlInverse symbolInverse a
        loFits cursorFits headsFit endsFit inputFits outputFits []
  simp only [trailingOriginalLateBinaryDecoder, frameRead, adviceRead,
    Option.bind_some, decodedRun, selected]

end TwoTapes.TrailingInput
