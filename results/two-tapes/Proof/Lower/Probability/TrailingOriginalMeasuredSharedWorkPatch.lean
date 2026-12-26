module

public import TrailingOriginalObservedCutResume
public import TrailingOriginalWorkFootprintReplay
public import TrailingOriginalMeasuredVisitAttachment

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- Read the supplied finite patch on the measured overlap and only
the parent frame everywhere else. -/
def trailingOriginalApplySharedWorkPatch {p : Nat} {Sym : Type}
    (parentTape : TapeView p Sym) (paid : Finset (Cell p))
    (values : { c : Cell p // c ∈ paid } → Option Sym) : TapeView p Sym :=
  fun c => if h : c ∈ paid then values ⟨c, h⟩ else parentTape c

/-- The exact original same-run parent frame plus the finite measured
sibling overlap suffices on every real child scan. The tape-value
argument is indexed solely by the genuine measured finite overlap. -/
theorem trailing_original_observed_shared_patch_covers_child_scans
    {p b H : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (T K leaf base : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (observed : runTrailingToReply M source coins T K start = some (finish, rows))
    (v : TwoTapes.LowerOverlap.Parent b H) (j : Fin b)
    (beforeParent : start.work.header.ordinal ≤ TwoTapes.LowerOverlap.parentStart b H leaf base v)
    (covered : TwoTapes.LowerOverlap.parentStart b H leaf base v +
      j.val * TwoTapes.LowerOverlap.childWidth b H leaf v.1 +
        TwoTapes.LowerOverlap.childWidth b H leaf v.1 ≤ T) :
    let measured := trailingOriginalMeasuredVisits M source coins T K observed
    let lo := TwoTapes.LowerOverlap.parentStart b H leaf base v
    let width := TwoTapes.LowerOverlap.childWidth b H leaf v.1
    let mid := lo + j.val * width
    let hi := mid + width
    let paid := TwoTapes.LowerOverlap.siblingOverlap measured b H leaf base v j
    ∃ (parentState entry endState : TrailingState p Q Sym Cmd)
      (preroot earlier body after : List (TrailingReport p Cmd Reply)),
      runTrailingToReply M source coins lo K start = some (parentState, preroot) ∧
      runTrailingToReply M source coins mid (K - preroot.length) parentState = some (entry, earlier) ∧
      runTrailingToReply M source coins hi (K - preroot.length - earlier.length) entry = some (endState, body) ∧
      rows = preroot ++ (earlier ++ (body ++ after)) ∧
      Agrees (trailingOriginalReportWorkFootprint body)
        ⟨entry.work.header, trailingOriginalApplySharedWorkPatch parentState.work.tape paid
          (fun c => entry.work.tape c.val)⟩ entry.work := by
  intro measured lo width mid hi paid
  have low : lo ≤ mid := Nat.le_add_right _ _
  have high : mid ≤ hi := Nat.le_add_right _ _
  obtain ⟨parentState, preroot, rest, atParent, whole, parentRun, _⟩ :=
    trailing_original_observed_cut_retains_exact_tail M source coins T lo K
      ⟨beforeParent, Nat.le_trans low (Nat.le_trans high covered)⟩ observed
  have parentClock := (trailing_observed_reply_cut_clock M source coins lo K atParent).1
  have fromParent : parentState.work.header.ordinal ≤ mid := by
    rw [parentClock]
    exact low
  obtain ⟨entry, endState, earlier, body, after, atEntry, childRun, _, restEq, _⟩ :=
    trailing_original_observed_between_cuts_own_run M source coins T mid hi (K - preroot.length)
      ⟨fromParent, high, covered⟩ parentRun
  have joined : rows = preroot ++ (earlier ++ (body ++ after)) :=
    whole.trans (congrArg (fun rs => preroot ++ rs) restEq)
  have earlierClock := trailing_observed_reply_cut_clock M source coins mid
    (K - preroot.length) atEntry
  have bodyClock := trailing_observed_reply_cut_clock M source coins hi
    (K - preroot.length - earlier.length) childRun
  have earlierWindow (r : TrailingReport p Cmd Reply) (member : r ∈ earlier) :
      lo ≤ r.ordinalBefore ∧ r.ordinalBefore < mid := by
    rw [← parentClock]
    exact ⟨(earlierClock.2.2 r member).1, (earlierClock.2.2 r member).2.1⟩
  have childWindow (r : TrailingReport p Cmd Reply) (member : r ∈ body) :
      mid ≤ r.ordinalBefore ∧ r.ordinalBefore < hi := by
    rw [← earlierClock.1]
    exact ⟨(bodyClock.2.2 r member).1, (bodyClock.2.2 r member).2.1⟩
  have inEarlier (r : TrailingReport p Cmd Reply) (member : r ∈ earlier) : r ∈ rows := by
    rw [joined]
    exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl member)))
  have inBody (r : TrailingReport p Cmd Reply) (member : r ∈ body) : r ∈ rows := by
    rw [joined]
    exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl member)))))
  have absoluteScan (rs : List (TrailingReport p Cmd Reply)) (l h : Nat)
      (inside : ∀ r ∈ rs, l ≤ r.ordinalBefore ∧ r.ordinalBefore < h)
      (included : ∀ r ∈ rs, r ∈ rows) (c : Cell p)
      (hit : trailingOriginalReportWorkFootprint rs c) :
      ∃ t : Fin rows.length,
        (l ≤ (rows[t.val]'t.isLt).ordinalBefore ∧ (rows[t.val]'t.isLt).ordinalBefore < h) ∧
        (rows[t.val]'t.isLt).workHeadsBefore c.1 = c.2 := by
    obtain ⟨r, member, atCell⟩ := hit
    obtain ⟨i, valid, exactRow⟩ := List.getElem_of_mem (included r member)
    refine ⟨⟨i, valid⟩, ?_, ?_⟩
    · simpa only [exactRow] using inside r member
    · simpa only [exactRow] using atCell.symm
  refine ⟨parentState, entry, endState, preroot, earlier, body, after,
    atParent, atEntry, childRun, joined, ⟨rfl, ?_⟩⟩
  intro c scanned
  change trailingOriginalApplySharedWorkPatch parentState.work.tape paid
    (fun x => entry.work.tape x.val) c = entry.work.tape c
  by_cases stored : c ∈ paid
  · unfold trailingOriginalApplySharedWorkPatch
    rw [dite_eq_left stored]
  · have unscanned : ¬ trailingOriginalReportWorkFootprint earlier c := by
      intro past
      have earlierAt := absoluteScan earlier lo mid earlierWindow inEarlier c past
      have childAt := absoluteScan body mid hi childWindow inBody c scanned
      have counted : (c.1, c.2) ∈ paid :=
        (trailing_original_sibling_overlap_iff_actual_scans M source coins T K leaf base observed
          v j c.1 c.2).mpr ⟨earlierAt, childAt⟩
      apply stored
      cases c
      exact counted
    unfold trailingOriginalApplySharedWorkPatch
    rw [dite_eq_right stored]
    exact (trailing_original_observed_preserves_unscanned_work_cell M source coins mid
      (K - preroot.length) atEntry c unscanned).symm

end TwoTapes.TrailingInput
