module

public import TrailingOriginalObservedPrefixReplay
public import TrailingOriginalSelectedWholeError

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- Number of genuine original query leaves in an advised suffix of
the tree. The advance bound permits at most two boundary leaves.
Clipping to the real leaf population never invents an off-tree entry. -/
def trailingOriginalLateProfileSize (N leaf leaves cursor radius : Nat) : Nat :=
  min (leaves - (cursor - N) / leaf) (radius / leaf + 2)

def trailingOriginalLateProfile {κ : Nat} (N leaf leaves cursor radius : Nat)
    (global : Nat → Fin κ → Nat) :
    Fin (trailingOriginalLateProfileSize N leaf leaves cursor radius) → Fin κ → Nat :=
  fun i => global ((cursor - N) / leaf + i.val)

/-- The replacement exposes no original loaded words. It has only
the bounded consecutive original query-leaf profile and the public
geometry; unused query positions are allowed a default. -/
def trailingOriginalLateProfileCommands {κ : Nat} (N T leaf leaves cursor radius : Nat)
    (profile : Fin (trailingOriginalLateProfileSize N leaf leaves cursor radius) → Fin κ → Nat) :
    CommandSchedule (StoreTuple κ) :=
  let first := (cursor - N) / leaf
  let counts := fun i =>
    if h : first ≤ i ∧ i - first < trailingOriginalLateProfileSize N leaf leaves cursor radius then
      profile ⟨i - first, h.2⟩
    else fun _ => 0
  fun pos =>
    if pos < T then
      if pos < N + N then
        some (queryStoreTuple (sourceLeafCommand counts N leaf pos))
      else some (fun _ => .test)
    else none

/-- Paper-size overhead for this actual finite input profile. -/
theorem trailing_original_late_profile_count_le (N leaf leaves cursor radius : Nat) :
    trailingOriginalLateProfileSize N leaf leaves cursor radius ≤ radius / leaf + 2 :=
  Nat.min_le_right _ _

/-- In the paid cursor span, every originally consultable query
address refers to a genuine profile entry. Beyond the query interval
both command sources are the same actual tests; there are no new
loading reads because this is the real after-first cursor. -/
theorem trailing_original_late_profile_agrees_at_paid_position
    {κ N : Nat} (T leaf leaves cursor radius pos : Nat) (positive : 0 < leaf)
    (exactLength : leaves * leaf = N)
    (afterLoad : N ≤ cursor) (first : cursor ≤ pos) (last : pos < cursor + radius)
    (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat) :
    paperBinaryStoreCommands N T words (sourceLeafCommand global N leaf) pos =
      trailingOriginalLateProfileCommands N T leaf leaves cursor radius
        (trailingOriginalLateProfile N leaf leaves cursor radius global) pos := by
  have noLoad : ¬ pos < N := Nat.not_lt_of_ge (Nat.le_trans afterLoad first)
  by_cases available : pos < T
  · by_cases inQuery : pos < N + N
    · let a := (cursor - N) / leaf
      let z := (pos - N) / leaf
      have lower : a ≤ z := Nat.div_le_div_right (Nat.sub_le_sub_right first _)
      have inside : z < leaves := by
        apply (Nat.div_lt_iff_lt_mul positive).2
        rw [exactLength]
        omega
      have rel : pos - N = (cursor - N) + (pos - cursor) := by omega
      have offset : (pos - cursor) / leaf ≤ radius / leaf := Nat.div_le_div_right (by omega)
      have carryEquation := Nat.add_div (a := cursor - N) (b := pos - cursor) (c := leaf) positive
      have upper : z ≤ a + radius / leaf + 1 := by
        change (pos - N) / leaf ≤ ((cursor - N) / leaf) + radius / leaf + 1
        rw [rel]
        split at carryEquation <;> omega
      have h1 : z - a < leaves - a := by omega
      have h2 : z - a < radius / leaf + 2 := by omega
      have fits : z - a < trailingOriginalLateProfileSize N leaf leaves cursor radius := by
        change z - a < min (leaves - a) (radius / leaf + 2)
        exact Nat.lt_min.mpr ⟨h1,h2⟩
      let rebuilt : Nat → Fin κ → Nat := fun i =>
        if h : a ≤ i ∧ i - a < trailingOriginalLateProfileSize N leaf leaves cursor radius then
          trailingOriginalLateProfile N leaf leaves cursor radius global ⟨i - a, h.2⟩
        else fun _ => 0
      have cell : rebuilt z = global z := by
        unfold rebuilt
        rw [dite_eq_left ⟨lower, fits⟩]
        change global (a + (z - a)) = global z
        rw [Nat.add_sub_of_le lower]
      have query : sourceLeafCommand global N leaf pos = sourceLeafCommand rebuilt N leaf pos := by
        change leafSlotTuple ((pos - N) % leaf) (global z) =
          leafSlotTuple ((pos - N) % leaf) (rebuilt z)
        rw [cell]
      have exactRight :
          trailingOriginalLateProfileCommands N T leaf leaves cursor radius
            (trailingOriginalLateProfile N leaf leaves cursor radius global) pos =
          some (queryStoreTuple (sourceLeafCommand rebuilt N leaf pos)) := by
        unfold trailingOriginalLateProfileCommands
        rw [ite_eq_left available, ite_eq_left inQuery]
      rw [exactRight]
      simpa only [paperBinaryStoreCommands, ite_eq_left available, dite_eq_right noLoad,
        ite_eq_left inQuery] using congrArg (fun q => some (queryStoreTuple q)) query
    · simp [paperBinaryStoreCommands, trailingOriginalLateProfileCommands, available, noLoad, inQuery]
  · simp [paperBinaryStoreCommands, trailingOriginalLateProfileCommands, available]

/-- Using only the finite advised command source, replay the actual
paid child input consultations at the same original work state,
latch, cursor, coin table and counters. This does not replace the
work tapes; the independent physical patch must justify that step. -/
theorem trailing_original_late_replay_from_clipped_query_profile
    {p κ N : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T leaf leaves radius cut fuel : Nat) (positive : 0 < leaf) (exactLength : leaves * leaf = N)
    (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat)
    {entry finish : TrailingState p Q Sym (StoreTuple κ)}
    {rows : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))}
    (afterLoad : N ≤ entry.cursor)
    (observed : runTrailingToReply M
      (paperBinaryStoreCommands N T words (sourceLeafCommand global N leaf))
      coins cut fuel entry = some (finish, rows))
    (span : ∀ row ∈ rows, ∀ seen : LatchedInput (StoreTuple κ), row.consulted = some seen →
      entry.cursor ≤ seen.position ∧ seen.position < entry.cursor + radius) :
    runTrailingToReply M
      (trailingOriginalLateProfileCommands N T leaf leaves entry.cursor radius
        (trailingOriginalLateProfile N leaf leaves entry.cursor radius global))
      coins cut fuel entry = some (finish, rows) := by
  refine trailing_original_observed_run_replays_consulted_source M _ _ coins cut fuel observed ?_
  intro row member seen found
  obtain ⟨low, high⟩ := span row member seen found
  exact trailing_original_late_profile_agrees_at_paid_position T leaf leaves entry.cursor radius
    seen.position positive exactLength afterLoad low high words global

end TwoTapes.TrailingInput
