module

public import TrailingOriginalPaperCanonicalWordStackSchedule

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.BalancedRateWindows TwoTapes.ReplyCutResource

/-- The real logical store state before input n on a fixed schedule.
The validity predicate below excludes missing scheduled commands. -/
def originalTrailingStoreStackAt {κ : Nat}
    (source : CommandSchedule (StoreTuple κ)) (i : Fin κ) : Nat → List Bool
  | 0 => []
  | n+1 => match source n with
      | none => originalTrailingStoreStackAt source i n
      | some cmd => originalVirtualStoreStackNext (cmd i) (originalTrailingStoreStackAt source i n)

def OriginalTrailingValidStoreSchedule {κ : Nat}
    (source : CommandSchedule (StoreTuple κ)) (T : Nat) : Prop :=
  (∀ n, n < T → (source n).isSome = true) ∧
  (∀ n, T ≤ n → source n = none) ∧
  ∀ n cmd, n < T → source n = some cmd →
    ∀ i, (cmd i = .pop ∨ cmd i = .test) →
      originalTrailingStoreStackAt source i n ≠ []

/-- Finite commands encoded as an exact terminating schedule. -/
def originalTrailingStoreScheduleOfWord {κ T : Nat}
    (word : Fin T → StoreTuple κ) : CommandSchedule (StoreTuple κ) :=
  fun i => if h : i < T then some (word ⟨i,h⟩) else none

theorem original_trailing_valid_schedule_is_fixed_word {κ T : Nat}
    (source : CommandSchedule (StoreTuple κ))
    (valid : OriginalTrailingValidStoreSchedule source T) :
    ∃ word : Fin T → StoreTuple κ, originalTrailingStoreScheduleOfWord word = source := by
  refine ⟨fun i => (source i.val).get (valid.1 i.val i.isLt), ?_⟩
  funext i
  unfold originalTrailingStoreScheduleOfWord
  by_cases inside : i < T
  · rw [dite_eq_left inside]
    exact Option.some_get _
  · rw [dite_eq_right inside]
    exact (valid.2.1 i (Nat.le_of_not_gt inside)).symm

private theorem original_trailing_canonical_source_some {κ N : Nat}
    (T n : Nat) (words : Fin κ → Fin N → Bool) (query : Nat → QueryTuple κ)
    (inside : n < T) : (paperBinaryStoreCommands N T words query n).isSome = true := by
  unfold paperBinaryStoreCommands
  rw [ite_eq_left inside]
  split
  · rfl
  · split <;> rfl

/-- The true prefix stack on the canonical word is not assumed: it
is exactly the existing source's scheduled stack by induction. -/
theorem original_trailing_canonical_stack_eq {κ N : Nat}
    (T : Nat) (words : Fin κ → Fin N → Bool) (query : Nat → QueryTuple κ)
    (i : Fin κ) (n : Nat) (inside : n ≤ T) :
    originalTrailingStoreStackAt (paperBinaryStoreCommands N T words query) i n =
      originalPaperWordStackAt words query i n := by
  induction n with
  | zero => exact (original_paper_word_stack_starts_empty words query i).symm
  | succ n ih =>
      have lt : n < T := Nat.lt_of_succ_le inside
      have supplied := original_trailing_canonical_source_some T n words query lt
      cases actual : paperBinaryStoreCommands N T words query n with
      | none => simp [actual] at supplied
      | some cmd =>
          simp only [originalTrailingStoreStackAt, actual, ih (Nat.le_of_lt lt)]
          exact (original_paper_word_stack_actual_update T n words query cmd lt actual i).symm

/-- Every one of the original canonical finite words is valid:
zero empty start, supplied input, exhausted schedule, and nonempty
actual stored stack for every pop or test. -/
theorem original_trailing_canonical_schedule_valid
    {κ half depth r N : Nat} (T unit : Nat)
    (sample : LabelTreeSample half (Fin κ → Fin r) depth) (words : Fin κ → Fin N → Bool)
    (nPos : 0 < N) (leafPos : 0 < 4 * ((2 * half) * unit))
    (extent : (4 * ((2 * half) * unit)) * (2 * half) ^ depth = N)
    (swing : depth * r ≤ 2 * half) :
    let query := sourceLeafCommand (samplePopTable unit sample) N (4 * ((2 * half) * unit))
    OriginalTrailingValidStoreSchedule (paperBinaryStoreCommands N T words query) T := by
  intro query
  refine ⟨fun n h => original_trailing_canonical_source_some T n words query h, ?_, ?_⟩
  · intro n outside
    unfold paperBinaryStoreCommands
    rw [ite_eq_right (Nat.not_lt.mpr outside)]
  · intro n cmd inside actual i reads
    rw [original_trailing_canonical_stack_eq T words query i n (Nat.le_of_lt inside)]
    exact original_paper_canonical_word_actual_ready T n unit sample words nPos leafPos
      extent swing cmd inside actual i reads

end TwoTapes.TrailingInput
