module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import StagedAdviceBitWords
public import TrailingOriginalFiniteIntervalEndpoints

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- Rebuild the finite patch mask solely from its two endpoints per
tape. No absolute original address or extra per-cell tag is encoded. -/
noncomputable def trailingOriginalEndpointPatchMask {p width : Nat}
    (iv : Fin p → TrailingOriginalRelativeInterval width) : Finset (Fin p × Fin width) := by
  classical
  exact Finset.univ.filter (fun c => trailingOriginalRelativeIntervalContains (iv c.1) c.2)

theorem trailing_original_endpoint_patch_membership {p width : Nat}
    (iv : Fin p → TrailingOriginalRelativeInterval width) (i : Fin p) (k : Fin width) :
    (i, k) ∈ trailingOriginalEndpointPatchMask iv ↔
      trailingOriginalRelativeIntervalContains (iv i) k := by
  simp [trailingOriginalEndpointPatchMask]

/-- The enumeration depends solely on the decoded endpoint mask, not
on any values or original work state. The abstract window-list decoder
requires a fixed function; this extensional enumeration may use choice. -/
noncomputable def trailingOriginalPatchOrder {α : Type} (mask : Finset α) :
    List {c : α // c ∈ mask} :=
  mask.attach.toList

theorem trailing_original_patch_order_length {α : Type} (mask : Finset α) :
    (trailingOriginalPatchOrder mask).length = mask.card := by
  rw [trailingOriginalPatchOrder, Finset.length_toList, Finset.card_attach]

/-- Exactly one tape alphabet codeword per member of the known mask. -/
noncomputable def trailingOriginalWritePatchSymbols {α Sym : Type} {β : Nat}
    (mask : Finset α) (code : Sym → BitVec β) (value : {c : α // c ∈ mask} → Sym) : List Bool :=
  writeWords ((trailingOriginalPatchOrder mask).map (fun c => code (value c)))

theorem trailing_original_patch_symbol_wire_length {α Sym : Type} {β : Nat}
    (mask : Finset α) (code : Sym → BitVec β) (value : {c : α // c ∈ mask} → Sym) :
    (trailingOriginalWritePatchSymbols mask code value).length = mask.card * β := by
  rw [trailingOriginalWritePatchSymbols, writeWords_length, List.length_map,
    trailing_original_patch_order_length]

/-- Read the exact number of symbol words from the endpoint-defined
mask; a missing or invalid symbol is not asserted to be a real
tape letter. The fixed-width parser leaves the rest of the advice. -/
noncomputable def trailingOriginalReadPatchSymbols {α Sym : Type} {β : Nat} [DecidableEq α]
    (mask : Finset α) (read : BitVec β → Option Sym) (bits : List Bool) :
    Option (({c : α // c ∈ mask} → Option Sym) × List Bool) := do
  let (words, tail) ← readWords β mask.card bits
  let cells := trailingOriginalPatchOrder mask
  return (fun c => (cells.zip words).findSome?
    (fun pair => if pair.1 = c then read pair.2 else none), tail)

private theorem original_mask_word_lookup_at {α Word Sym : Type} [DecidableEq α]
    (cells : List α) (value : α → Sym) (code : Sym → Word) (read : Word → Option Sym)
    (inverse : ∀ x, read (code x) = some x)
    (x : α) (member : x ∈ cells) :
    (cells.zip (cells.map (fun c => code (value c)))).findSome?
      (fun pair => if pair.1 = x then read pair.2 else none) = some (value x) := by
  induction cells with
  | nil => cases member
  | cons y tail ih =>
    by_cases same : y = x
    · subst y
      simp only [List.map_cons, List.zip_cons_cons, List.findSome?_cons, ite_true, inverse]
    · have inTail : x ∈ tail := by
        rcases List.mem_cons.mp member with wrong | good
        · exact False.elim (same wrong.symm)
        · exact good
      simpa only [List.map_cons, List.zip_cons_cons, List.findSome?_cons, ite_eq_right same]
        using ih inTail

theorem trailing_original_patch_symbols_exact_roundtrip {α Sym : Type} {β : Nat} [DecidableEq α]
    (mask : Finset α) (code : Sym → BitVec β) (read : BitVec β → Option Sym)
    (inverse : ∀ x, read (code x) = some x)
    (value : {c : α // c ∈ mask} → Sym) (tail : List Bool) :
    trailingOriginalReadPatchSymbols mask read (trailingOriginalWritePatchSymbols mask code value ++ tail) =
      some (fun c => some (value c), tail) := by
  let cells := trailingOriginalPatchOrder mask
  let words := cells.map (fun c => code (value c))
  have count : words.length = mask.card := by
    change (cells.map (fun c => code (value c))).length = mask.card
    rw [List.length_map]
    exact trailing_original_patch_order_length mask
  have parsed := readWords_writeWords words tail
  rw [count] at parsed
  have same (x : {c : α // c ∈ mask}) :
      (cells.zip words).findSome? (fun pair => if pair.1 = x then read pair.2 else none) =
        some (value x) :=
    original_mask_word_lookup_at cells value code read inverse x
      (Finset.mem_toList.mpr (Finset.mem_attach mask x))
  change (do
      let (found, rest) ← readWords β mask.card (writeWords words ++ tail)
      return (fun c => (cells.zip found).findSome?
        (fun pair => if pair.1 = c then read pair.2 else none), rest)) =
    some (fun c => some (value c), tail)
  rw [parsed]
  change some (fun c => (cells.zip words).findSome?
      (fun pair => if pair.1 = c then read pair.2 else none), tail) =
    some (fun c => some (value c), tail)
  exact congrArg some (Prod.ext (funext same) rfl)

end TwoTapes.TrailingInput
