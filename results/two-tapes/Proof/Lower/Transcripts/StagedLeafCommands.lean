module

public import TrailingOriginalSelectedWholeError

@[expose] public section

/-! The actual §7 child command array decoded from the leaf pop counts. -/

namespace TwoTapes.StagedDecoder

/-- Consecutive global query leaf records, from the explicitly supplied
zero-based first leaf. Every record gives the κ physical-input commands'
logical-store pop counts; it gives no data bits. -/
structure LeafPopAdvice (κ : Nat) where
  firstLeaf : Nat
  counts : Array (Fin κ → Nat)

abbrev ValidLeafCounts {κ : Nat} (leafLen : Nat) (r : Fin κ → Nat) :=
  ∀ i, leafLen / 4 ≤ r i ∧ r i ≤ 3 * (leafLen / 4)

/-- Decode one absolute query ordinal. Reject invalid leaf length, loading
ordinals, missing count rows, and out-of-range pop counts. -/
def decodeLeafOrdinal {κ : Nat} (queryBase leafLen : Nat) (a : LeafPopAdvice κ)
    (ordinal : Nat) : Option (QueryTuple κ) := do
  if ordinal < queryBase then none else
  if leafLen = 0 then none else
  let queryIndex := ordinal - queryBase
  let leaf := queryIndex / leafLen
  if leaf < a.firstLeaf then none else
  let row ← a.counts[leaf - a.firstLeaf]?
  if ValidLeafCounts leafLen row then some (leafSlotTuple (queryIndex % leafLen) row)
  else none

theorem decode_leaf_ordinal_correct {κ : Nat} (globalCounts : Nat → Fin κ → Nat)
    (queryBase leafLen ordinal : Nat) (a : LeafPopAdvice κ)
    (hLen : 0 < leafLen) (hBase : queryBase ≤ ordinal)
    (hFirst : a.firstLeaf ≤ (ordinal - queryBase) / leafLen)
    (hRow : a.counts[((ordinal - queryBase) / leafLen) - a.firstLeaf]? =
      some (globalCounts ((ordinal - queryBase) / leafLen)))
    (hCount : ValidLeafCounts leafLen (globalCounts ((ordinal - queryBase) / leafLen))) :
    decodeLeafOrdinal queryBase leafLen a ordinal =
      some (sourceLeafCommand globalCounts queryBase leafLen ordinal) := by
  have hb : ¬ ordinal < queryBase := Nat.not_lt_of_le hBase
  have hl : leafLen ≠ 0 := Nat.ne_of_gt hLen
  have hf : ¬ (ordinal - queryBase) / leafLen < a.firstLeaf := Nat.not_lt_of_le hFirst
  simp [decodeLeafOrdinal, sourceLeafCommand, hb, hl, hf, hRow, hCount]

def collectCommands {Cmd : Type} (lookup : Nat → Option Cmd) :
    Nat → Nat → Option (List Cmd)
  | _, 0 => some []
  | first, n + 1 => do
    let cmd ← lookup first
    let later ← collectCommands lookup (first + 1) n
    return cmd :: later

/-- A semantic slice of n consecutive stages starting at first. -/
def sourceCommandSlice {Cmd : Type} (source : Nat → Cmd) : Nat → Nat → List Cmd
  | _, 0 => []
  | first, n + 1 => source first :: sourceCommandSlice source (first + 1) n

/-- Produce the actual finite command array; an ordinal outside the
requested length is not consulted. m counts stages, not physical ticks. -/
def decodeChildCommands {κ : Nat} (queryBase leafLen first m : Nat) (a : LeafPopAdvice κ) :
    Option (Array (QueryTuple κ)) := do
  let cmds ← collectCommands (decodeLeafOrdinal queryBase leafLen a) first m
  return cmds.toArray

theorem sourceCommandSlice_get_index {Cmd : Type} (source : Nat → Cmd) (first m j : Nat)
    (hj : j < m) :
    (sourceCommandSlice source first m)[j]? = some (source (first + j)) := by
  induction m generalizing first j with
  | zero => exact False.elim ((Nat.not_lt_zero j) hj)
  | succ m ih =>
    cases j with
    | zero => simp [sourceCommandSlice]
    | succ j =>
      have hcomm : first + 1 + j = first + (j + 1) := by omega
      change (sourceCommandSlice source (first + 1) m)[j]? =
        some (source (first + (j + 1)))
      rw [← hcomm]
      exact ih (first + 1) j (Nat.lt_of_succ_lt_succ hj)

private theorem collectCommands_eq {Cmd : Type} (lookup : Nat → Option Cmd)
    (source : Nat → Cmd) (first m : Nat)
    (h : ∀ j < m, lookup (first + j) = some (source (first + j))) :
    collectCommands lookup first m = some (sourceCommandSlice source first m) := by
  induction m generalizing first with
  | zero => rfl
  | succ m ih =>
    have hfirst : lookup first = some (source first) := by
      simpa only [Nat.add_zero] using h 0 (Nat.zero_lt_succ m)
    have htail (j : Nat) (hj : j < m) :
        lookup (first + 1 + j) = some (source (first + 1 + j)) := by
      have hcomm : first + 1 + j = first + (j + 1) := by omega
      rw [hcomm]
      exact h (j + 1) (Nat.succ_lt_succ hj)
    simp [collectCommands, sourceCommandSlice, hfirst, ih (first + 1) htail]

/-- The actual count fields, one record for every leaf intersecting the
child's command range, reconstruct that command range exactly. -/
theorem decode_child_commands_correct {κ : Nat} (globalCounts : Nat → Fin κ → Nat)
    (queryBase leafLen first m : Nat) (a : LeafPopAdvice κ)
    (hLen : 0 < leafLen) (hBase : queryBase ≤ first)
    (hRows : ∀ j < m,
      a.firstLeaf ≤ (first + j - queryBase) / leafLen ∧
      a.counts[((first + j - queryBase) / leafLen) - a.firstLeaf]? =
        some (globalCounts ((first + j - queryBase) / leafLen)))
    (hCounts : ∀ leaf, ValidLeafCounts leafLen (globalCounts leaf)) :
    decodeChildCommands queryBase leafLen first m a =
      some ((sourceCommandSlice (sourceLeafCommand globalCounts queryBase leafLen) first m).toArray) := by
  have hc := collectCommands_eq (decodeLeafOrdinal queryBase leafLen a)
    (sourceLeafCommand globalCounts queryBase leafLen) first m (by
      intro j hj
      obtain ⟨hf, hr⟩ := hRows j hj
      exact decode_leaf_ordinal_correct globalCounts queryBase leafLen (first + j) a hLen
        (Nat.le_trans hBase (Nat.le_add_right _ _)) hf hr (hCounts _))
  simp [decodeChildCommands, hc]

end TwoTapes.StagedDecoder
