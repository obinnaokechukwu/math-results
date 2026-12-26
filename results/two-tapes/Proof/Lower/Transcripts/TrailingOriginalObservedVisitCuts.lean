module

public import ReplyCutResourceCore

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource

/-- Number of real recorded ticks whose pre-reply ordinal precedes the
designated cut. This never makes a cut from a missing execution. -/
def trailingOriginalReplyCutTime {p : Nat} {Cmd Reply : Type}
    (rows : List (TrailingReport p Cmd Reply)) (cut : Nat) : Nat :=
  rows.countP (fun r => decide (r.ordinalBefore < cut))

theorem trailing_original_reply_cut_time_mono {p : Nat} {Cmd Reply : Type}
    (rows : List (TrailingReport p Cmd Reply)) {a b : Nat} (inside : a ≤ b) :
    trailingOriginalReplyCutTime rows a ≤ trailingOriginalReplyCutTime rows b := by
  unfold trailingOriginalReplyCutTime
  apply List.countP_mono_left
  intro row _ seen
  exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true seen) inside)

theorem trailing_original_reply_cut_time_zero {p : Nat} {Cmd Reply : Type}
    (rows : List (TrailingReport p Cmd Reply)) :
    trailingOriginalReplyCutTime rows 0 = 0 := by
  unfold trailingOriginalReplyCutTime
  apply List.countP_eq_zero.mpr
  intro row _ impossible
  exact Nat.not_lt_zero _ (of_decide_eq_true impossible)

/-- The clock reaches the end of the exact real activated observation,
not the next possible output or an artificial successful tick. -/
theorem trailing_original_reply_cut_time_final
    {p : Nat} {Q Cmd Sym Reply : Type} (M : TrailingMachine p Q Cmd Sym Reply)
    (source : CommandSchedule Cmd) (coins : CoinTable) (cut fuel : Nat)
    {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (obs : runTrailingToReply M source coins cut fuel start = some (finish, rows)) :
    trailingOriginalReplyCutTime rows cut = rows.length := by
  have stamp := trailing_observed_reply_cut_clock M source coins cut fuel obs
  unfold trailingOriginalReplyCutTime
  apply List.countP_eq_length.mpr
  intro row member
  exact decide_eq_true (stamp.2.2 row member).2.1

/-- Real reply cuts derived only from the actual recorded preceding rows. -/
def trailingOriginalObservedReplyCuts
    {p : Nat} {Q Cmd Sym Reply : Type} (M : TrailingMachine p Q Cmd Sym Reply)
    (source : CommandSchedule Cmd) (coins : CoinTable) (cut fuel : Nat)
    {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (obs : runTrailingToReply M source coins cut fuel start = some (finish, rows)) :
    ReplyCuts cut rows.length :=
  ⟨trailingOriginalReplyCutTime rows, trailing_original_reply_cut_time_mono rows,
    trailing_original_reply_cut_time_zero rows,
    trailing_original_reply_cut_time_final M source coins cut fuel obs⟩

/-- On nondecreasing original old ordinals, membership in the actual clock
prefix is exactly the tick's pre-reply ordinal predicate. -/
theorem trailing_original_reply_cut_index_iff
    {p : Nat} {Cmd Reply : Type} (rows : List (TrailingReport p Cmd Reply))
    (ordered : rows.Pairwise (fun a b => a.ordinalBefore ≤ b.ordinalBefore))
    (cut i : Nat) (inside : i < rows.length) :
    i < trailingOriginalReplyCutTime rows cut ↔ (rows[i]'inside).ordinalBefore < cut := by
  induction rows generalizing i with
  | nil => simp at inside
  | cons row rows ih =>
    have order := List.pairwise_cons.mp ordered
    by_cases before : row.ordinalBefore < cut
    · have headAccepted : decide (row.ordinalBefore < cut) = true := decide_eq_true before
      have counted : trailingOriginalReplyCutTime (row :: rows) cut =
          trailingOriginalReplyCutTime rows cut + 1 :=
        List.countP_cons_of_pos headAccepted
      rw [counted]
      cases i with
      | zero =>
        change 0 < trailingOriginalReplyCutTime rows cut + 1 ↔ row.ordinalBefore < cut
        exact ⟨fun _ => before, fun _ => Nat.zero_lt_succ _⟩
      | succ k =>
        have inTail : k < rows.length := Nat.lt_of_succ_lt_succ
          (by simpa only [List.length_cons] using inside)
        change Nat.succ k < Nat.succ (trailingOriginalReplyCutTime rows cut) ↔
          (rows[k]'inTail).ordinalBefore < cut
        exact Nat.succ_lt_succ_iff.trans (ih order.2 k inTail)
    · have none : trailingOriginalReplyCutTime (row :: rows) cut = 0 := by
        apply List.countP_eq_zero.mpr
        intro later member taken
        have atCut := of_decide_eq_true taken
        rcases List.mem_cons.mp member with same | memTail
        · exact before (same ▸ atCut)
        · exact before (Nat.lt_of_le_of_lt (order.1 later memTail) atCut)
      rw [none]
      constructor
      · intro impossible
        exact False.elim ((Nat.not_lt_zero _) impossible)
      · intro beforeCut
        have notThere := List.countP_eq_zero.mp none _ (List.getElem_mem inside)
        exact False.elim (notThere (decide_eq_true beforeCut))

/-- Exact original tick-window correspondence. The prefix and child
cut are taken on the same observed report list. Thus old-ordinal child
scans and physical contiguous time slices are not different traces. -/
theorem trailing_original_observed_child_scan_index_iff
    {p : Nat} {Q Cmd Sym Reply : Type} (M : TrailingMachine p Q Cmd Sym Reply)
    (source : CommandSchedule Cmd) (coins : CoinTable) (cut fuel : Nat)
    {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (obs : runTrailingToReply M source coins cut fuel start = some (finish, rows))
    (lo hi i : Nat) (inside : i < rows.length) :
    let cuts := trailingOriginalObservedReplyCuts M source coins cut fuel obs
    cuts.cut lo ≤ i ∧ i < cuts.cut hi ↔
      lo ≤ (rows[i]'inside).ordinalBefore ∧ (rows[i]'inside).ordinalBefore < hi := by
  have order := (trailing_observed_reply_cut_clock M source coins cut fuel obs).2.1
  have lower := trailing_original_reply_cut_index_iff rows order lo i inside
  have upper := trailing_original_reply_cut_index_iff rows order hi i inside
  change trailingOriginalReplyCutTime rows lo ≤ i ∧ i < trailingOriginalReplyCutTime rows hi ↔
    lo ≤ (rows[i]'inside).ordinalBefore ∧ (rows[i]'inside).ordinalBefore < hi
  constructor
  · intro actual
    exact ⟨Nat.le_of_not_gt (fun early => Nat.not_lt_of_ge actual.1 (lower.mpr early)),
      upper.mp actual.2⟩
  · intro actual
    exact ⟨Nat.le_of_not_gt (fun early => Nat.not_lt_of_ge actual.1 (lower.mp early)),
      upper.mpr actual.2⟩

end TwoTapes.TrailingInput
