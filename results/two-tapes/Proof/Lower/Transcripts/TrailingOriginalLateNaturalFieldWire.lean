module

public import StagedAdviceBitWords

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- Fixed-width natural fields, without separators. The width check is
part of the honest inverse theorem; overflowing values are not passed
off as accurately represented by a modular code. -/
def trailingOriginalWriteNatFields {n : Nat} (w : Nat) (values : Fin n → Nat) : List Bool :=
  writeWords (List.ofFn fun i => BitVec.ofNat w (values i))

/-- Consume exactly n numeric fields and preserve the remaining bits.
No original word, data-dependent enumeration or count header is read. -/
def trailingOriginalReadNatFields (w n : Nat) (bits : List Bool) :
    Option ((Fin n → Nat) × List Bool) := do
  let (fields, rest) ← readWords w n bits
  if h : fields.length = n then
    some (fun i => (fields[i.val]'(by rw [h]; exact i.isLt)).toNat, rest)
  else none

/-- A typed population matrix is laid out one literal leaf row at a
time with the existing fixed-width word code. Its row count is supplied
by the public output width or the already decoded real input cursor. -/
def trailingOriginalWriteNatRows (w κ : Nat) : {n : Nat} →
    (Fin n → Fin κ → Nat) → List Bool
  | 0, _ => []
  | _ + 1, values =>
    trailingOriginalWriteNatFields w (values 0) ++
      trailingOriginalWriteNatRows w κ (fun i => values i.succ)

def trailingOriginalReadNatRows (w κ : Nat) : (n : Nat) → List Bool →
    Option ((Fin n → Fin κ → Nat) × List Bool)
  | 0, bits => some (fun i => Fin.elim0 i, bits)
  | n + 1, bits => do
    let (row, rest) ← trailingOriginalReadNatFields w κ bits
    let (rows, tail) ← trailingOriginalReadNatRows w κ n rest
    return (Fin.cases row rows, tail)

theorem trailing_original_nat_fields_bit_length {n : Nat} (w : Nat) (values : Fin n → Nat) :
    (trailingOriginalWriteNatFields w values).length = n * w := by
  unfold trailingOriginalWriteNatFields
  rw [writeWords_length, List.length_ofFn]

theorem trailing_original_nat_fields_wire_roundtrip {n : Nat} (w : Nat) (values : Fin n → Nat)
    (fits : ∀ i, values i < 2 ^ w) (tail : List Bool) :
    trailingOriginalReadNatFields w n (trailingOriginalWriteNatFields w values ++ tail) =
      some (values, tail) := by
  let fields := List.ofFn (fun i : Fin n => BitVec.ofNat w (values i))
  have nFields : fields.length = n := List.length_ofFn
  have packed : readWords w n (writeWords fields ++ tail) = some (fields, tail) := by
    simpa only [nFields] using readWords_writeWords fields tail
  change (do
    let (found, rest) ← readWords w n (writeWords fields ++ tail)
    if h : found.length = n then
      some (fun i : Fin n => (found[i.val]'(by rw [h]; exact i.isLt)).toNat, rest)
    else none) = some (values, tail)
  rw [packed]
  change (if h : fields.length = n then
    some (fun i : Fin n => (fields[i.val]'(by rw [h]; exact i.isLt)).toNat, tail)
    else none) = some (values, tail)
  rw [dite_eq_left nFields]
  apply congrArg some
  refine Prod.ext ?_ rfl
  funext i
  have valueAt : fields[i.val]'(by rw [nFields]; exact i.isLt) =
      BitVec.ofNat w (values i) := by
    exact List.getElem_ofFn _
  change (fields[i.val]'(by rw [nFields]; exact i.isLt)).toNat = values i
  rw [valueAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (fits i)]

theorem trailing_original_nat_rows_bit_length {n : Nat} (w κ : Nat) (values : Fin n → Fin κ → Nat) :
    (trailingOriginalWriteNatRows w κ values).length = n * (κ * w) := by
  induction n with
  | zero =>
    change 0 = 0 * (κ * w)
    exact (Nat.zero_mul _).symm
  | succ n ih =>
    change (trailingOriginalWriteNatFields w (values 0) ++
      trailingOriginalWriteNatRows w κ (fun i : Fin n => values i.succ)).length =
      (n + 1) * (κ * w)
    rw [List.length_append, trailing_original_nat_fields_bit_length, ih, Nat.succ_mul, Nat.add_comm]

theorem trailing_original_nat_rows_wire_roundtrip {n : Nat} (w κ : Nat)
    (values : Fin n → Fin κ → Nat) (fits : ∀ r i, values r i < 2 ^ w) (tail : List Bool) :
    trailingOriginalReadNatRows w κ n (trailingOriginalWriteNatRows w κ values ++ tail) =
      some (values, tail) := by
  induction n generalizing tail with
  | zero =>
    change some ((fun i : Fin 0 => Fin.elim0 i), tail) = some (values, tail)
    apply congrArg some
    refine Prod.ext ?_ rfl
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    let rest := trailingOriginalWriteNatRows w κ (fun r : Fin n => values r.succ) ++ tail
    rw [show trailingOriginalWriteNatRows w κ values ++ tail =
        trailingOriginalWriteNatFields w (values 0) ++ rest by
      change (trailingOriginalWriteNatFields w (values 0) ++
        trailingOriginalWriteNatRows w κ (fun r : Fin n => values r.succ)) ++ tail = _
      exact List.append_assoc _ _ _]
    have first := trailing_original_nat_fields_wire_roundtrip w (values 0) (fits 0) rest
    have others := ih (fun r : Fin n => values r.succ) (fun r i => fits r.succ i) tail
    change (do
      let (row, more) ← trailingOriginalReadNatFields w κ
        (trailingOriginalWriteNatFields w (values 0) ++ rest)
      let (rows, tail') ← trailingOriginalReadNatRows w κ n more
      return (Fin.cases row rows, tail')) = some (values, tail)
    rw [first]
    have parsed : trailingOriginalReadNatRows w κ n rest =
        some ((fun r : Fin n => values r.succ), tail) := others
    change (do
      let (rows, tail') ← trailingOriginalReadNatRows w κ n rest
      return (Fin.cases (values 0) rows, tail')) = some (values, tail)
    rw [parsed]
    change some (Fin.cases (values 0) (fun r : Fin n => values r.succ), tail) =
      some (values, tail)
    apply congrArg some
    refine Prod.ext ?_ rfl
    funext i
    refine Fin.cases ?_ (fun r => ?_) i
    · rfl
    · rfl

end TwoTapes.TrailingInput
