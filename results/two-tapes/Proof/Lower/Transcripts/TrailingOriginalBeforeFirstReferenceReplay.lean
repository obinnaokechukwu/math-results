module

public import TrailingOriginalObservedPrefixReplay
public import TrailingInputConsultLocation
public import TrailingOriginalSelectedWholeError

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

private theorem original_paper_commands_agree_outside_query
    {κ N : Nat} (T : Nat) (words : Fin κ → Fin N → Bool)
    (left right : Nat → QueryTuple κ) (ordinal : Nat)
    (outside : ¬ (N ≤ ordinal ∧ ordinal < N + N)) :
    paperBinaryStoreCommands N T words left ordinal = paperBinaryStoreCommands N T words right ordinal := by
  by_cases inInput : ordinal < T
  · by_cases loading : ordinal < N
    · simp [paperBinaryStoreCommands, inInput, loading]
    · have noQuery : ¬ ordinal < N + N := fun h => outside ⟨Nat.le_of_not_gt loading, h⟩
      simp [paperBinaryStoreCommands, inInput, loading, noQuery]
  · simp [paperBinaryStoreCommands, inInput]

/-- Before the genuine first query consultation, the original child
output prefix is reproduced with any fixed reference query schedule.
The observed prefix is cut from the successful original whole run.
The replacement has the same original loaded words, fixed physical
coin table, cap, and actual prefix transition records. -/
theorem trailing_original_before_first_child_reference_replay
    {p κ N : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool))
    (coins : CoinTable) (T horizon fuel lo hi : Nat)
    (words : Fin κ → Fin N → Bool) (query reference : Nat → QueryTuple κ)
    (initial : ReplayState p Q Sym) (zero : initial.header.ordinal = 0)
    (child : lo ≤ hi ∧ hi ≤ horizon)
    {finish : TrailingState p Q Sym (StoreTuple κ)}
    {rows : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))}
    (observed : runTrailingToReply M (paperBinaryStoreCommands N T words query)
      coins horizon fuel (trailingInitial initial) = some (finish, rows))
    (beforeFirst : trailingChildConsultCase N N lo hi rows = .beforeFirst) :
    ∃ (mid : TrailingState p Q Sym (StoreTuple κ))
       (before after : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))),
      rows = before ++ after ∧
      runTrailingToReply M (paperBinaryStoreCommands N T words query)
        coins hi fuel (trailingInitial initial) = some (mid, before) ∧
      runTrailingToReply M (paperBinaryStoreCommands N T words reference)
        coins hi fuel (trailingInitial initial) = some (mid, before) := by
  let left := paperBinaryStoreCommands N T words query
  let right := paperBinaryStoreCommands N T words reference
  have noBefore : ¬ observedTrailingQueryBefore N N hi rows :=
    (actual_trailing_child_consultation_split M left coins horizon fuel N N lo hi
      initial zero child observed).1.mp beforeFirst
  have startLe : (trailingInitial (Cmd := StoreTuple κ) initial).work.header.ordinal ≤ hi := by
    change initial.header.ordinal ≤ hi
    rw [zero]
    exact Nat.zero_le _
  obtain ⟨mid, before, after, firstCut, chronological⟩ :=
    trailing_original_observed_run_has_exact_cut_prefix M left coins horizon hi fuel
      ⟨startLe, child.2⟩ observed
  have allOld := (trailing_observed_reply_cut_clock M left coins hi fuel firstCut).2.2
  have agrees (row : TrailingReport p (StoreTuple κ) (Fin κ → Bool)) (member : row ∈ before)
      (seen : LatchedInput (StoreTuple κ)) (read : row.consulted = some seen) :
      left seen.position = right seen.position := by
    have outside : ¬ (N ≤ seen.position ∧ seen.position < N + N) := by
      intro inQuery
      have whole : row ∈ rows := by
        rw [chronological]
        exact List.mem_append.mpr (Or.inl member)
      have matched : trailingQueryConsultation N N row = true := by
        simpa only [trailingQueryConsultation, read] using
          (decide_eq_true inQuery)
      exact noBefore ⟨row, whole, matched, (allOld row member).2.1⟩
    exact original_paper_commands_agree_outside_query T words query reference seen.position outside
  have same := trailing_original_observed_run_replays_consulted_source M left right coins hi fuel
    firstCut agrees
  exact ⟨mid, before, after, chronological, firstCut, same⟩

end TwoTapes.TrailingInput
