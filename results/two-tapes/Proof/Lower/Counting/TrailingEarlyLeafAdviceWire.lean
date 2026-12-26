module

public import StagedAdviceBitWords
public import StagedLeafCommands
public import StockFinRectEnumeration

@[expose] public section

/-! Before-first advice: only local consecutive leaf pop-count fields. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder
open TwoTapes.ReplyCutResource

def earlyLeafCountWords {κ r : Nat} (w : Nat) (rows : Fin r → Fin κ → Nat)
    (fits : ∀ j i, rows j i < 2 ^ w) : List (BitVec w) :=
  List.ofFn (fun k : Fin (r * κ) =>
    let pos := rectDecode k
    BitVec.ofNatLT (rows pos.1 pos.2) (fits pos.1 pos.2))

/-- No mode, address, data bit, physical duration, header, or tape data
is supplied by this separate advice packet. Width and row count are
derived by the caller from the public size/leaf geometry. -/
def encodeEarlyLeafCounts {κ r : Nat} (w : Nat) (rows : Fin r → Fin κ → Nat)
    (fits : ∀ j i, rows j i < 2 ^ w) : List Bool :=
  writeWords (earlyLeafCountWords w rows fits)

/-- Strict exact parse at known width and row count, in the already
verified stock row-major indexing. -/
def readEarlyLeafCounts (κ r w : Nat) (bits : List Bool) : Option (Fin r → Fin κ → Nat) := do
  let (values, tail) ← readWords w (r * κ) bits
  if tail.isEmpty then
    if exactSize : values.length = r * κ then
      some (fun j i =>
        let k := rectEncode j i
        (values[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.le_of_eq exactSize.symm))).toNat)
    else none
  else none

def readEarlyLeafAdvice {κ : Nat} (r w : Nat) (bits : List Bool) : Option (LeafPopAdvice κ) :=
  (readEarlyLeafCounts κ r w bits).map (fun counts => ⟨0, Array.ofFn counts⟩)

/-- Honest in-range counts have exactly r*κ fixed-width words and
decode back to those same counts, with local first leaf zero. -/
theorem early_leaf_count_advice_exact_wire {κ r : Nat} (w : Nat)
    (rows : Fin r → Fin κ → Nat) (fits : ∀ j i, rows j i < 2 ^ w) :
    (encodeEarlyLeafCounts w rows fits).length = r * κ * w ∧
    readEarlyLeafCounts κ r w (encodeEarlyLeafCounts w rows fits) = some rows ∧
    readEarlyLeafAdvice r w (encodeEarlyLeafCounts w rows fits) =
      some (⟨0, Array.ofFn rows⟩ : LeafPopAdvice κ) := by
  let fields : List (BitVec w) := earlyLeafCountWords w rows fits
  have fieldsLength : fields.length = r * κ := List.length_ofFn
  have lengthEq : (encodeEarlyLeafCounts w rows fits).length = r * κ * w := by
    change (writeWords fields).length = r * κ * w
    rw [writeWords_length, fieldsLength]
  have parsed : readWords w (r * κ) (encodeEarlyLeafCounts w rows fits) = some (fields, []) := by
    change readWords w (r * κ) (writeWords fields) = some (fields, [])
    simpa only [fieldsLength, List.append_nil] using (readWords_writeWords fields [])
  let recovered (j : Fin r) (i : Fin κ) : Nat :=
    let k := rectEncode j i
    (fields[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.le_of_eq fieldsLength.symm))).toNat
  have parsedForm : readEarlyLeafCounts κ r w (encodeEarlyLeafCounts w rows fits) =
      some recovered := by
    simp [readEarlyLeafCounts, parsed, fieldsLength, recovered]
  have decoded : recovered = rows := by
    funext j i
    let k := rectEncode j i
    have entry : fields[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.le_of_eq fieldsLength.symm)) =
        BitVec.ofNatLT (rows (rectDecode k).1 (rectDecode k).2)
          (fits (rectDecode k).1 (rectDecode k).2) := by
      simp only [fields, earlyLeafCountWords, List.getElem_ofFn] <;> rfl
    change (fields[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.le_of_eq fieldsLength.symm))).toNat =
      rows j i
    rw [entry, BitVec.toNat_ofNatLT]
    change rows (rectDecode (rectEncode j i)).1 (rectDecode (rectEncode j i)).2 = rows j i
    rw [rect_decode_encode]
  have decodedRows : readEarlyLeafCounts κ r w (encodeEarlyLeafCounts w rows fits) = some rows :=
    parsedForm.trans (congrArg some decoded)
  exact ⟨lengthEq, decodedRows, by simp [readEarlyLeafAdvice, decodedRows]⟩

/-- If a whole leaf pays for its κ count fields at the stated rate,
the aligned whole-child packet of r rows pays at the same rate.
The public numerical rate assumption remains explicit. -/
theorem early_leaf_count_advice_fits_rate {κ r : Nat}
    (w leafLen denominator : Nat) (hDen : 0 < denominator)
    (rows : Fin r → Fin κ → Nat) (fits : ∀ j i, rows j i < 2 ^ w)
    (rowRate : (κ * w) * denominator ≤ leafLen) :
    (encodeEarlyLeafCounts w rows fits).length ≤ (r * leafLen) / denominator := by
  rw [(early_leaf_count_advice_exact_wire w rows fits).1]
  apply (Nat.le_div_iff_mul_le hDen).mpr
  calc
    _ = r * ((κ * w) * denominator) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left r rowRate

end TwoTapes.TrailingInput
