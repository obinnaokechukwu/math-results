module

public import StagedQuarterSelection

@[expose] public section

/-! Data-window offsets from the actual reconstructed logical-store pops. -/

namespace TwoTapes.StagedDecoder

def popAt {κ : Nat} (cmds : Array (QueryTuple κ)) (i : Fin κ) (j : Nat) : Bool :=
  match cmds[j]? with
  | none => false
  | some row => decide (row i = .pop)

/-- Count pop commands in stages [0,j), with no contribution from j itself.
This is the zero-based offset for a pop at stage j in its child's window. -/
def prefixPopCount {κ : Nat} (cmds : Array (QueryTuple κ)) (i : Fin κ) : Nat → Nat
  | 0 => 0
  | j + 1 => prefixPopCount cmds i j + if popAt cmds i j then 1 else 0

theorem prefixPopCount_le {κ : Nat} (cmds : Array (QueryTuple κ)) (i : Fin κ) (j : Nat) :
    prefixPopCount cmds i j ≤ j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    by_cases hp : popAt cmds i j = true
    · simpa [prefixPopCount, hp, Nat.succ_eq_add_one] using Nat.succ_le_succ ih
    · simpa [prefixPopCount, hp] using Nat.le_trans ih (Nat.le_succ j)

private theorem prefixPopCount_mono {κ : Nat} (cmds : Array (QueryTuple κ)) (i : Fin κ)
    (a b : Nat) (h : a ≤ b) : prefixPopCount cmds i a ≤ prefixPopCount cmds i b := by
  induction b generalizing a with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero h
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases he : a = b + 1
    · subst a
      exact Nat.le_refl _
    · have hb : a ≤ b := by omega
      have hstep : prefixPopCount cmds i b ≤ prefixPopCount cmds i (b + 1) := by
        change prefixPopCount cmds i b ≤ prefixPopCount cmds i b +
          (if popAt cmds i b then 1 else 0)
        exact Nat.le_add_right _ _
      exact Nat.le_trans (ih a hb) hstep

theorem prefixPopCount_strict_after_pop {κ a b : Nat} (cmds : Array (QueryTuple κ)) (i : Fin κ)
    (h : a < b) (hp : popAt cmds i a = true) :
    prefixPopCount cmds i a < prefixPopCount cmds i b := by
  have hstep : prefixPopCount cmds i (a + 1) = prefixPopCount cmds i a + 1 := by
    simp [prefixPopCount, hp]
  have hs : prefixPopCount cmds i a < prefixPopCount cmds i (a + 1) := by
    rw [hstep]
    exact Nat.lt_succ_self _
  exact Nat.lt_of_lt_of_le hs (prefixPopCount_mono cmds i (a + 1) b (Nat.succ_le_of_lt h))

def selectedBitOffset {κ : Nat} (q ν : Nat) (cmds : Array (QueryTuple κ))
    (i : Fin κ) (k : Fin ν) : Nat :=
  prefixPopCount cmds i (selectedStage q ν k)

/-- Actual selected stages are all-pop even when commands are obtained
by decoding the finite, separately supplied pop-count records. -/
theorem decoded_selected_pops {κ q ν : Nat} (hq : 0 < q)
    (globalCounts : Nat → Fin κ → Nat) (hCounts : ∀ l, ValidLeafCounts (4 * q) (globalCounts l))
    (queryBase firstLeaf first m : Nat) (a : LeafPopAdvice κ)
    (hAligned : first = queryBase + firstLeaf * (4 * q))
    (hRows : ∀ j < m,
      a.firstLeaf ≤ (first + j - queryBase) / (4 * q) ∧
      a.counts[((first + j - queryBase) / (4 * q)) - a.firstLeaf]? =
        some (globalCounts ((first + j - queryBase) / (4 * q))))
    (hPrefix : 4 * ν ≤ m) {commands : Array (QueryTuple κ)}
    (decoded : decodeChildCommands queryBase (4 * q) first m a = some commands) :
    ∀ (k : Fin ν) (i : Fin κ), popAt commands i (selectedStage q ν k) = true := by
  have hLen : 0 < 4 * q := by omega
  have hBase : queryBase ≤ first := by rw [hAligned]; exact Nat.le_add_right _ _
  have hExpected := decode_child_commands_correct globalCounts queryBase (4 * q) first m a
    hLen hBase hRows hCounts
  have hArray : commands =
      (sourceCommandSlice (sourceLeafCommand globalCounts queryBase (4 * q)) first m).toArray :=
    Option.some.inj (decoded.symm.trans hExpected)
  intro k i
  let j := selectedStage q ν k
  have hj : j < m := Nat.lt_of_lt_of_le (selectedStage_in_window q ν k) hPrefix
  have hLookup : commands[j]? =
      some (sourceLeafCommand globalCounts queryBase (4 * q) (first + j)) := by
    rw [hArray, List.getElem?_toArray]
    exact sourceCommandSlice_get_index (sourceLeafCommand globalCounts queryBase (4 * q))
      first m j hj
  have hOp : sourceLeafCommand globalCounts queryBase (4 * q) (first + j) i = .pop := by
    rw [hAligned]
    exact sourceLeafCommand_selected_pop hq globalCounts hCounts queryBase firstLeaf ν k i
  change popAt commands i j = true
  simp [popAt, hLookup, hOp]

/-- On one store, the k-th selected reply refers to the bit at the number
of *earlier* pops, not its selected rank k. Different finer pop counts
can therefore yield different injective offsets within the same window. -/
theorem selected_offsets_inject_into_window {κ q ν : Nat} (hq : 0 < q)
    (cmds : Array (QueryTuple κ)) (i : Fin κ)
    (hPop : ∀ k : Fin ν, popAt cmds i (selectedStage q ν k) = true) :
    ∃ f : Fin ν → Fin (4 * ν), Function.Injective f ∧
      ∀ k, (f k).val = selectedBitOffset q ν cmds i k := by
  have hBound (k : Fin ν) : selectedBitOffset q ν cmds i k < 4 * ν :=
    Nat.lt_of_le_of_lt (prefixPopCount_le cmds i (selectedStage q ν k))
      (selectedStage_in_window q ν k)
  let f (k : Fin ν) : Fin (4 * ν) := ⟨selectedBitOffset q ν cmds i k, hBound k⟩
  refine ⟨f, ?_, fun _ => rfl⟩
  intro a b hab
  have hEq : selectedBitOffset q ν cmds i a = selectedBitOffset q ν cmds i b :=
    congrArg Fin.val hab
  rcases Nat.lt_trichotomy a.val b.val with h | h | h
  · have hs := quarterStage_increasing hq h
    have hs' : selectedBitOffset q ν cmds i a < selectedBitOffset q ν cmds i b :=
      prefixPopCount_strict_after_pop cmds i hs (hPop a)
    exact False.elim (Nat.ne_of_lt hs' hEq)
  · exact Fin.ext h
  · have hs := quarterStage_increasing hq h
    have hs' : selectedBitOffset q ν cmds i b < selectedBitOffset q ν cmds i a :=
      prefixPopCount_strict_after_pop cmds i hs (hPop b)
    exact False.elim (Nat.ne_of_lt hs' hEq.symm)

end TwoTapes.StagedDecoder
