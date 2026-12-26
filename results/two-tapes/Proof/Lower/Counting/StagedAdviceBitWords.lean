module

public import Init

@[expose] public section

/-! Actual fixed-width Boolean serialization for §7 numeric advice fields. -/

namespace TwoTapes.StagedDecoder

def wordBits {w : Nat} (x : BitVec w) : List Bool :=
  List.ofFn (fun i : Fin w => x.getLsbD i.val)

theorem wordBits_length {w : Nat} (x : BitVec w) : (wordBits x).length = w := by
  exact List.length_ofFn

/-- Read exactly a little-endian word of the given width, rejecting a short
or overlong argument rather than padding it with false bits. -/
def readWord (w : Nat) (bits : List Bool) : Option (BitVec w) :=
  if h : bits.length = w then some ((BitVec.ofBoolListLE bits).cast h) else none

theorem readWord_wordBits {w : Nat} (x : BitVec w) :
    readWord w (wordBits x) = some x := by
  rw [readWord, dite_eq_left (wordBits_length x)]
  apply congrArg some
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  calc
    _ = (BitVec.ofBoolListLE (wordBits x)).getLsbD i :=
      BitVec.getLsbD_cast (wordBits_length x) _
    _ = (wordBits x).getD i false := BitVec.getLsbD_ofBoolListLE
    _ = x.getLsbD i := by
      simp only [List.getD_eq_getElem?_getD, wordBits, List.getElem?_ofFn,
        dite_eq_left hi, Option.getD_some]

def writeWords {w : Nat} (xs : List (BitVec w)) : List Bool :=
  xs.flatMap wordBits

theorem writeWords_length {w : Nat} (xs : List (BitVec w)) :
    (writeWords xs).length = xs.length * w := by
  induction xs with
  | nil => simp [writeWords]
  | cons x rest ih =>
    change (wordBits x ++ writeWords rest).length = (rest.length + 1) * w
    rw [List.length_append, wordBits_length, ih, Nat.succ_mul, Nat.add_comm]

/-- Extract count fixed-width words and preserve the suffix. No separator
between words is encoded. -/
def readWords (w : Nat) : Nat → List Bool → Option (List (BitVec w) × List Bool)
  | 0, bits => some ([], bits)
  | count + 1, bits => do
    let x ← readWord w (bits.take w)
    let (xs, rest) ← readWords w count (bits.drop w)
    return (x :: xs, rest)

theorem readWords_writeWords {w : Nat} (xs : List (BitVec w)) (tail : List Bool) :
    readWords w xs.length (writeWords xs ++ tail) = some (xs, tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    let rest := writeWords xs ++ tail
    have htake : (wordBits x ++ rest).take w = wordBits x := by
      simpa only [wordBits_length] using
        (List.take_append_length (l₁ := wordBits x) (l₂ := rest))
    have hdrop : (wordBits x ++ rest).drop w = rest := by
      simpa only [wordBits_length] using
        (List.drop_append_length (l₁ := wordBits x) (l₂ := rest))
    have hrest : readWords w xs.length rest = some (xs, tail) := ih
    have h : readWords w (xs.length + 1) (wordBits x ++ rest) = some (x :: xs, tail) := by
      simp [readWords, htake, hdrop, readWord_wordBits, hrest]
    simpa [writeWords, rest, List.append_assoc] using h

/-- Refuse a natural value that does not fit rather than silently taking
its value modulo 2^w. -/
def writeBoundedNat (w x : Nat) : Option (List Bool) :=
  if x < 2 ^ w then some (wordBits (BitVec.ofNat w x)) else none

theorem writeBoundedNat_roundtrip (w x : Nat) (h : x < 2 ^ w) :
    ∃ bits, writeBoundedNat w x = some bits ∧ bits.length = w ∧
      (readWord w bits).map BitVec.toNat = some x := by
  refine ⟨wordBits (BitVec.ofNat w x), ?_, wordBits_length _, ?_⟩
  · simp [writeBoundedNat, h]
  · rw [readWord_wordBits]
    change some (BitVec.ofNat w x).toNat = some x
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

end TwoTapes.StagedDecoder
