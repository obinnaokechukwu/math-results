module

public import TrailingOriginalLateFixedGeometryWire
public import TrailingOriginalLateOldCommandWire
public import TrailingOriginalLateEndpointPatchWire
public import TrailingOriginalLateFrameWire
public import TrailingOriginalLateClippedQueryAdvice

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- Complete finite advice for the actual after-first branch. Its
patch domain comes from the paid endpoint wire, and the two genuine
input/output profile dimensions need not be equal. -/
structure TrailingOriginalLateWireAdvice
    (p κ N T leaf leaves radius outRows : Nat) (Q Sym : Type) where
  geometry : TrailingOriginalLateWireGeometry p T (3 * radius + 1)
  control : Q
  old : Option (StoreTuple κ)
  patch : {x : Fin p × Fin (3 * radius + 1) // x ∈ trailingOriginalEndpointPatchMask geometry.intervals} → Sym
  input : Fin (trailingOriginalLateProfileSize N leaf leaves geometry.cursor.val radius) → Fin κ → Nat
  output : Fin outRows → Fin κ → Nat

noncomputable def trailingOriginalWriteLateAdvice
    {p κ N T leaf leaves radius outRows c β : Nat} {Q Sym : Type}
    (w : Nat) (controlCode : Q → BitVec c) (symbolCode : Sym → BitVec β)
    (a : TrailingOriginalLateWireAdvice p κ N T leaf leaves radius outRows Q Sym) : List Bool :=
  trailingOriginalWriteLateWireGeometry w a.geometry ++
    writeWords [controlCode a.control] ++
    trailingOriginalWriteOldCommand a.old ++
    trailingOriginalWritePatchSymbols (trailingOriginalEndpointPatchMask a.geometry.intervals)
      symbolCode a.patch ++
    trailingOriginalWriteNatRows w κ a.input ++
    trailingOriginalWriteNatRows w κ a.output

noncomputable def trailingOriginalReadLateAdvice {c β : Nat} {Q Sym : Type}
    (p κ N T leaf leaves radius outRows w : Nat)
    (readControl : BitVec c → Option Q) (readSymbol : BitVec β → Option Sym) (bits : List Bool) :
    Option (TrailingOriginalLateWireAdvice p κ N T leaf leaves radius outRows Q Sym × List Bool) :=
  (trailingOriginalReadLateWireGeometry p T (3 * radius + 1) w bits).bind fun header =>
    let geometry := header.1
    (readWords c 1 header.2).bind fun controlWords =>
      (match controlWords.1 with
        | [word] => readControl word
        | _ => none).bind fun control =>
        (trailingOriginalReadOldCommand κ controlWords.2).bind fun old =>
          (trailingOriginalReadPatchSymbols
            (trailingOriginalEndpointPatchMask geometry.intervals) readSymbol old.2).bind fun maybePatch =>
            (trailingOriginalRequireSymbols maybePatch.1).bind fun patch =>
              (trailingOriginalReadNatRows w κ
                (trailingOriginalLateProfileSize N leaf leaves geometry.cursor.val radius) maybePatch.2).bind fun input =>
                (trailingOriginalReadNatRows w κ outRows input.2).bind fun output =>
                  some (⟨geometry, control, old.1, patch, input.1, output.1⟩, output.2)


theorem trailing_original_late_advice_wire_length
    {p κ N T leaf leaves radius outRows c β : Nat} {Q Sym : Type}
    (w : Nat) (controlCode : Q → BitVec c) (symbolCode : Sym → BitVec β)
    (a : TrailingOriginalLateWireAdvice p κ N T leaf leaves radius outRows Q Sym) :
    (trailingOriginalWriteLateAdvice w controlCode symbolCode a).length ≤
      (3 * p + 2) * w + c + (1 + 2 * κ) +
      (trailingOriginalEndpointPatchMask a.geometry.intervals).card * β +
      (trailingOriginalLateProfileSize N leaf leaves a.geometry.cursor.val radius + outRows) * (κ * w) := by
  have oldBound := trailing_original_old_command_wire_length a.old
  simp only [trailingOriginalWriteLateAdvice, List.length_append,
    trailing_original_late_wire_geometry_bit_length, writeWords_length, List.length_singleton,
    Nat.one_mul, trailing_original_patch_symbol_wire_length, trailing_original_nat_rows_bit_length,
    Nat.add_mul]
  omega

theorem trailing_original_late_advice_wire_roundtrip
    {p κ N T leaf leaves radius outRows c β : Nat} {Q Sym : Type}
    (w : Nat) (controlCode : Q → BitVec c) (symbolCode : Sym → BitVec β)
    (readControl : BitVec c → Option Q) (readSymbol : BitVec β → Option Sym)
    (controlInverse : ∀ x, readControl (controlCode x) = some x)
    (symbolInverse : ∀ x, readSymbol (symbolCode x) = some x)
    (a : TrailingOriginalLateWireAdvice p κ N T leaf leaves radius outRows Q Sym)
    (loFits : a.geometry.lo.val < 2 ^ w) (cursorFits : a.geometry.cursor.val < 2 ^ w)
    (headsFit : ∀ i, (a.geometry.heads i).val < 2 ^ w)
    (endsFit : ∀ i, (a.geometry.intervals i).low.val < 2 ^ w ∧
      (a.geometry.intervals i).high.val < 2 ^ w)
    (inputFits : ∀ r i, a.input r i < 2 ^ w) (outputFits : ∀ r i, a.output r i < 2 ^ w)
    (tail : List Bool) :
    trailingOriginalReadLateAdvice p κ N T leaf leaves radius outRows w readControl readSymbol
      (trailingOriginalWriteLateAdvice w controlCode symbolCode a ++ tail) = some (a, tail) := by
  let mask := trailingOriginalEndpointPatchMask a.geometry.intervals
  let toOut := trailingOriginalWriteNatRows w κ a.output ++ tail
  let toIn := trailingOriginalWriteNatRows w κ a.input ++ toOut
  let toPatch := trailingOriginalWritePatchSymbols mask symbolCode a.patch ++ toIn
  let toOld := trailingOriginalWriteOldCommand a.old ++ toPatch
  let toControl := writeWords [controlCode a.control] ++ toOld
  have header := trailing_original_late_wire_geometry_roundtrip w a.geometry
    loFits cursorFits headsFit endsFit toControl
  have control : readWords c 1 toControl = some ([controlCode a.control], toOld) :=
    readWords_writeWords [controlCode a.control] toOld
  have old : trailingOriginalReadOldCommand κ toOld = some (a.old, toPatch) :=
    trailing_original_old_command_wire_roundtrip a.old toPatch
  have patch : trailingOriginalReadPatchSymbols
      (trailingOriginalEndpointPatchMask a.geometry.intervals) readSymbol toPatch =
      some (fun x => some (a.patch x), toIn) :=
    trailing_original_patch_symbols_exact_roundtrip mask symbolCode readSymbol
      symbolInverse a.patch toIn
  have allPatch : trailingOriginalRequireSymbols (fun x => some (a.patch x)) = some a.patch :=
    trailing_original_require_symbols_exact (fun x => some (a.patch x)) a.patch (fun _ => rfl)
  have input : trailingOriginalReadNatRows w κ
      (trailingOriginalLateProfileSize N leaf leaves a.geometry.cursor.val radius) toIn =
      some (a.input, toOut) :=
    trailing_original_nat_rows_wire_roundtrip w κ a.input inputFits toOut
  have output : trailingOriginalReadNatRows w κ outRows toOut = some (a.output, tail) :=
    trailing_original_nat_rows_wire_roundtrip w κ a.output outputFits tail
  rw [show trailingOriginalWriteLateAdvice w controlCode symbolCode a ++ tail =
      trailingOriginalWriteLateWireGeometry w a.geometry ++ toControl by
    simp only [trailingOriginalWriteLateAdvice, List.append_assoc]
    rfl]
  simp only [trailingOriginalReadLateAdvice, header, Option.bind_some, control, controlInverse,
    old, patch, allPatch, input, output]

end TwoTapes.TrailingInput
