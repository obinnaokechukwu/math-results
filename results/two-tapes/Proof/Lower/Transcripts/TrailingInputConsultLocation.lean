module

public import TrailingInputReportClock

@[expose] public section

/-! Appendix B's three cases for the genuine first query consultation. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- A query consultation is an actual read, not a head movement.
For the balanced hard source the query range is [N, 2N). -/
def trailingQueryConsultation {p : Nat} {Cmd Reply : Type}
    (queryStart queryWidth : Nat) (report : TrailingReport p Cmd Reply) : Bool :=
  match report.consulted with
  | none => false
  | some seen => decide (queryStart ≤ seen.position ∧ seen.position < queryStart + queryWidth)

def firstObservedQueryConsultation {p : Nat} {Cmd Reply : Type}
    (queryStart queryWidth : Nat) (rows : List (TrailingReport p Cmd Reply)) :
    Option (TrailingReport p Cmd Reply) :=
  rows.find? (trailingQueryConsultation queryStart queryWidth)

inductive TrailingChildConsultCase where
  | beforeFirst
  | afterFirst
  | crossesFirst
  deriving DecidableEq

/-- Consultations at old ordinal 'lo' are in the interval; those
at old ordinal 'hi' are not. No observed query read by the end of
the interval is the before-first case. -/
def trailingChildConsultCase {p : Nat} {Cmd Reply : Type}
    (queryStart queryWidth lo hi : Nat) (rows : List (TrailingReport p Cmd Reply)) :
    TrailingChildConsultCase :=
  match firstObservedQueryConsultation queryStart queryWidth rows with
  | none => .beforeFirst
  | some first =>
    if first.ordinalBefore < lo then .afterFirst
    else if first.ordinalBefore < hi then .crossesFirst
    else .beforeFirst

/-- Some actual query read was made strictly before the output cut. -/
def observedTrailingQueryBefore {p : Nat} {Cmd Reply : Type}
    (queryStart queryWidth upper : Nat) (rows : List (TrailingReport p Cmd Reply)) : Prop :=
  ∃ report ∈ rows, trailingQueryConsultation queryStart queryWidth report = true ∧
    report.ordinalBefore < upper

/-- The executable classifier reflects all three chronological cases
for a half-open reply interval within a genuine finite observation.
The crossing branch uses its actual first tagged read and satisfies
the input availability rule at that same tick. No reachability is
asserted when the observation fails. -/
theorem actual_trailing_child_consultation_split
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (coins : CoinTable) (cut fuel queryStart queryWidth lo hi : Nat)
    (initial : ReplayState p Q Sym) (_startsAtZero : initial.header.ordinal = 0)
    (child : lo ≤ hi ∧ hi ≤ cut)
    {finish : TrailingState p Q Sym Cmd} {rows : List (TrailingReport p Cmd Reply)}
    (observation :
      runTrailingToReply M source coins cut fuel (trailingInitial initial) = some (finish, rows)) :
    let cls := trailingChildConsultCase queryStart queryWidth lo hi rows
    (cls = .beforeFirst ↔ ¬ observedTrailingQueryBefore queryStart queryWidth hi rows) ∧
    (cls = .afterFirst ↔ observedTrailingQueryBefore queryStart queryWidth lo rows) ∧
    (cls = .crossesFirst ↔ ∃ report seen,
      firstObservedQueryConsultation queryStart queryWidth rows = some report ∧
      report.consulted = some seen ∧
      queryStart ≤ seen.position ∧ seen.position < queryStart + queryWidth ∧
      seen.position = report.cursorBefore ∧ seen.position ≤ report.ordinalBefore ∧
      lo ≤ report.ordinalBefore ∧ report.ordinalBefore < hi) := by
  dsimp only
  let hit : TrailingReport p Cmd Reply → Bool := trailingQueryConsultation queryStart queryWidth
  by_cases missing : firstObservedQueryConsultation queryStart queryWidth rows = none
  · have scanNone : rows.find? hit = none := missing
    have noHit := List.find?_eq_none.mp scanNone
    have noQuery (upper : Nat) : ¬ observedTrailingQueryBefore queryStart queryWidth upper rows := by
      rintro ⟨report, inRows, matched, _⟩
      exact noHit report inRows matched
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨fun _ => noQuery hi, fun _ => by simp [trailingChildConsultCase, missing]⟩
    · constructor
      · intro impossible
        simp [trailingChildConsultCase, missing] at impossible
      · intro present
        exact False.elim (noQuery lo present)
    · constructor
      · intro impossible
        simp [trailingChildConsultCase, missing] at impossible
      · rintro ⟨report, _, impossible, _⟩
        simp [missing] at impossible
  · obtain ⟨first, actualFirst⟩ := Option.ne_none_iff_exists'.mp missing
    have scanSome : rows.find? hit = some first := actualFirst
    have firstHere : first ∈ rows := List.mem_of_find?_eq_some scanSome
    have firstHit : hit first = true := List.find?_some scanSome
    obtain ⟨earlier, later, rowsSplit, earlierNoHit⟩ := (List.find?_eq_some_iff_append.mp scanSome).2
    have actualClock := trailing_observed_reply_cut_clock M source coins cut fuel observation
    have tailOrdered : (first :: later).Pairwise (fun a b => a.ordinalBefore ≤ b.ordinalBefore) :=
      (List.pairwise_append.mp (by simpa only [rowsSplit] using actualClock.2.1)).2.1
    have earliest (report : TrailingReport p Cmd Reply) (inRows : report ∈ rows)
        (matched : hit report = true) : first.ordinalBefore ≤ report.ordinalBefore := by
      have inSplit : report ∈ earlier ++ first :: later := by simpa only [rowsSplit] using inRows
      rcases List.mem_append.mp inSplit with inEarlier | inSuffix
      · have impossible : (!hit report) = true := earlierNoHit report inEarlier
        simp [matched] at impossible
      · rcases List.mem_cons.mp inSuffix with same | inLater
        · subst report
          exact Nat.le_refl _
        · exact (List.pairwise_cons.mp tailOrdered).1 report inLater
    have byCut (upper : Nat) :
        observedTrailingQueryBefore queryStart queryWidth upper rows ↔ first.ordinalBefore < upper := by
      constructor
      · rintro ⟨report, inRows, matched, before⟩
        exact Nat.lt_of_le_of_lt (earliest report inRows matched) before
      · intro before
        exact ⟨first, firstHere, firstHit, before⟩
    obtain ⟨tag, tagEq, tagRange⟩ :
        ∃ tag : LatchedInput Cmd, first.consulted = some tag ∧
          queryStart ≤ tag.position ∧ tag.position < queryStart + queryWidth := by
      have hits : trailingQueryConsultation queryStart queryWidth first = true := firstHit
      cases readTag : first.consulted with
      | none => simp [trailingQueryConsultation, readTag] at hits
      | some seen =>
        have checked : decide (queryStart ≤ seen.position ∧
            seen.position < queryStart + queryWidth) = true := by
          simpa only [trailingQueryConsultation, readTag] using hits
        refine ⟨seen, ?_, of_decide_eq_true checked⟩
        first | exact readTag | rfl
    have authentic := (actualClock.2.2 first firstHere).2.2 tag tagEq
    refine ⟨?_, ?_, ?_⟩
    · rw [byCut hi]
      by_cases beforeLo : first.ordinalBefore < lo
      · have beforeHi := Nat.lt_of_lt_of_le beforeLo child.1
        simp [trailingChildConsultCase, actualFirst, beforeLo, beforeHi]
      · by_cases beforeHi : first.ordinalBefore < hi <;>
          simp [trailingChildConsultCase, actualFirst, beforeLo, beforeHi]
    · rw [byCut lo]
      by_cases beforeLo : first.ordinalBefore < lo
      · simp [trailingChildConsultCase, actualFirst, beforeLo]
      · by_cases beforeHi : first.ordinalBefore < hi <;>
          simp [trailingChildConsultCase, actualFirst, beforeLo, beforeHi]
    · constructor
      · intro crosses
        have notBeforeLo : ¬ first.ordinalBefore < lo := by
          intro beforeLo
          simp [trailingChildConsultCase, actualFirst, beforeLo] at crosses
        have beforeHi : first.ordinalBefore < hi := by
          by_cases h : first.ordinalBefore < hi
          · exact h
          · simp [trailingChildConsultCase, actualFirst, notBeforeLo, h] at crosses
        exact ⟨first, tag, actualFirst, tagEq, tagRange.1, tagRange.2,
          authentic.1, authentic.2.1, Nat.le_of_not_lt notBeforeLo, beforeHi⟩
      · rintro ⟨report, _, found, _, _, _, _, _, atLo, beforeHi⟩
        have same : first = report := Option.some.inj (actualFirst.symm.trans found)
        have notBeforeLo : ¬ first.ordinalBefore < lo := by
          rw [same]
          exact Nat.not_lt_of_ge atLo
        have beforeHiFirst : first.ordinalBefore < hi := by
          rw [same]
          exact beforeHi
        simp [trailingChildConsultCase, actualFirst, notBeforeLo, beforeHiFirst]

end TwoTapes.TrailingInput
