module

public import TrailingOriginalLateClippedQueryAdvice
public import TrailingOriginalFinitePatchedWorkReplay
public import TrailingOriginalActualDecoderFuelAndClock
public import TrailingOriginalBoundedDecoderCursor

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- Reproduce the *same* actual child on the given original coin
table, using a clipped finite input profile and a finite parent strip
with the actual paid patch simultaneously. Compute the bounded cursor
before forming the profile. The public radius is used as fuel, not the
private original remaining cap. Only the work coordinate origin and
the numerical report cursor may change; each original whole reply
and its ordinal and coin use are preserved. -/
theorem trailing_original_actual_child_joint_finite_replay
    {p κ N : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T leaf leaves radius cut fuel : Nat) (leafPos : 0 < leaf) (querySize : leaves * leaf = N)
    (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat)
    (origin : Fin p → Int) (blank : Sym) (parentTape : TapeView p Sym) (paid : Finset (Cell p))
    {entry finish : TrailingState p Q Sym (StoreTuple κ)}
    {body : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))}
    (observed : runTrailingToReply M
      (paperBinaryStoreCommands N T words (sourceLeafCommand global N leaf)) coins cut fuel entry =
      some (finish, body))
    (bodyPaid : body.length ≤ radius) (afterLoad : N ≤ entry.cursor)
    (span : ∀ report ∈ body, ∀ seen : LatchedInput (StoreTuple κ), report.consulted = some seen →
      entry.cursor ≤ seen.position ∧ seen.position < entry.cursor + radius)
    (chart : ∀ report ∈ body, ∀ i : Fin p, ∃ offset : Fin (3 * radius + 1),
      report.workHeadsBefore i = (offset.val : Int) + origin i)
    (patch : Agrees (trailingOriginalReportWorkFootprint body)
      ⟨entry.work.header, trailingOriginalApplySharedWorkPatch parentTape paid
        (fun c => entry.work.tape c.val)⟩ entry.work) :
    let cursor := min entry.cursor T
    let profile := trailingOriginalLateProfile N leaf leaves cursor radius global
    let source := trailingOriginalLateProfileCommands N T leaf leaves cursor radius profile
    let mask := trailingOriginalLocalOverlapMask (width := 3 * radius + 1) origin paid
    let frame (i : Fin p) (j : Fin (3 * radius + 1)) :=
      (parentTape (trailingOriginalAbsoluteStripCell origin (i, j))).getD blank
    let values (c : {c : TrailingOriginalLocalWorkCell p (3 * radius + 1) // c ∈ mask}) :=
      (entry.work.tape (trailingOriginalAbsoluteStripCell origin c.val)).getD blank
    let relative := trailingOriginalRebaseState origin entry
    let start := { relative with cursor := cursor, work := { relative.work with tape := trailingOriginalReadPatchedStrip frame mask values } }
    ∃ decoded replay,
      runTrailingToReply M source coins cut radius start = some (decoded, replay) ∧
      replay.map trailingOriginalForgetReportCursor =
        (body.map (trailingOriginalRebaseReport origin)).map trailingOriginalForgetReportCursor ∧
      trailingOriginalLateProfileSize N leaf leaves cursor radius ≤ radius / leaf + 2 ∧
      mask.card ≤ paid.card := by
  intro cursor profile source mask frame values relative start
  let literal := paperBinaryStoreCommands N T words (sourceLeafCommand global N leaf)
  have facts := (trailing_observed_reply_cut_clock M literal coins cut fuel observed).2.2
  have replaceInput : runTrailingToReply M source coins cut fuel entry = some (finish, body) := by
    apply trailing_original_observed_run_replays_consulted_source M literal source coins cut fuel observed
    intro report member seen recorded
    have positiveSource : literal seen.position = some seen.symbol :=
      ((facts report member).2.2 seen recorded).2.2
    have available : seen.position < T := by
      by_cases availableNow : seen.position < T
      · exact availableNow
      · have noSource : literal seen.position = none := by
          simp only [literal, paperBinaryStoreCommands, ite_eq_right availableNow]
        rw [noSource] at positiveSource
        contradiction
    obtain ⟨lower, upper⟩ := span report member seen recorded
    have inside : entry.cursor ≤ T := Nat.le_trans lower (Nat.le_of_lt available)
    have sameCursor : cursor = entry.cursor := Nat.min_eq_left inside
    change literal seen.position =
      trailingOriginalLateProfileCommands N T leaf leaves cursor radius
        (trailingOriginalLateProfile N leaf leaves cursor radius global) seen.position
    rw [sameCursor]
    exact trailing_original_late_profile_agrees_at_paid_position T leaf leaves entry.cursor radius
      seen.position leafPos querySize afterLoad lower upper words global
  have short : runTrailingToReply M source coins cut radius entry = some (finish, body) :=
    trailing_original_completed_run_accepts_report_length_cap M source coins cut fuel radius
      replaceInput bodyPaid
  obtain ⟨workExit, finiteRun⟩ :=
    trailing_original_child_replays_from_finite_patched_strip (width := 3 * radius + 1)
      M source coins origin blank parentTape paid cut radius short chart patch
  let unboundedStart := { relative with work := { relative.work with tape := trailingOriginalReadPatchedStrip frame mask values } }
  change runTrailingToReply M source coins cut radius unboundedStart =
    some (workExit, body.map (trailingOriginalRebaseReport origin)) at finiteRun
  have sourceEnd (pos : Nat) (afterEnd : T ≤ pos) : source pos = none := by
    change trailingOriginalLateProfileCommands N T leaf leaves cursor radius profile pos = none
    simp only [trailingOriginalLateProfileCommands, ite_eq_right (Nat.not_lt_of_ge afterEnd)]
  obtain ⟨decoded, replay, ran, _, sameRows⟩ :=
    trailing_original_actual_run_has_bounded_replay_cursor M source coins T cut radius sourceEnd finiteRun
  change runTrailingToReply M source coins cut radius start = some (decoded, replay) at ran
  exact ⟨decoded, replay, ran, sameRows,
    trailing_original_late_profile_count_le N leaf leaves cursor radius,
    trailing_original_local_overlap_symbols_at_most_paid (width := 3 * radius + 1) origin paid⟩

end TwoTapes.TrailingInput
