module

public import TrailingObservedAbsoluteReply

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- The existing original selected absolute-reply selector can be
applied to the literal resumed child body, not just the whole trace.
Every ordinal in that child has a true emission. Its old absolute
ordinal agrees in the whole list, with no fallback tuple. -/
theorem trailing_original_child_whole_reply_is_body_reply
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (root lo hi K ordinal : Nat) (rootLe : root ≤ lo)
    (selected : lo ≤ ordinal ∧ ordinal < hi)
    {start parent entry finish : TrailingState p Q Sym Cmd}
    {rows pre earlier body after : List (TrailingReport p Cmd Reply)}
    (atParent : runTrailingToReply M source coins root K start = some (parent, pre))
    (toEntry : runTrailingToReply M source coins lo (K - pre.length) parent = some (entry, earlier))
    (inChild : runTrailingToReply M source coins hi (K - pre.length - earlier.length) entry = some (finish, body))
    (whole : rows = pre ++ (earlier ++ (body ++ after))) :
    ∃ reply, trailingAbsoluteReplyAt body ordinal = some reply ∧
      trailingAbsoluteReplyAt rows ordinal = some reply := by
  have rootFacts := trailing_observed_reply_cut_clock M source coins root K atParent
  have entryFacts := trailing_observed_reply_cut_clock M source coins lo (K - pre.length) toEntry
  have inRange : entry.work.header.ordinal ≤ ordinal ∧ ordinal < hi := by
    rw [entryFacts.1]
    exact selected
  obtain ⟨reply, found⟩ := actual_trailing_completed_ordinal_has_reply M source coins hi
    (K - pre.length - earlier.length) ordinal inRange inChild
  let lookup (r : TrailingReport p Cmd Reply) :=
    if r.ordinalBefore = ordinal then r.reply else none
  have preNo : pre.findSome? lookup = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro row seen
    have before : row.ordinalBefore < root := (rootFacts.2.2 row seen).2.1
    have different : row.ordinalBefore ≠ ordinal :=
      Nat.ne_of_lt (Nat.lt_of_lt_of_le before (Nat.le_trans rootLe selected.1))
    exact ite_eq_right different
  have earlierNo : earlier.findSome? lookup = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro row seen
    have before : row.ordinalBefore < lo := (entryFacts.2.2 row seen).2.1
    have different : row.ordinalBefore ≠ ordinal :=
      Nat.ne_of_lt (Nat.lt_of_lt_of_le before selected.1)
    exact ite_eq_right different
  refine ⟨reply, found, ?_⟩
  change body.findSome? lookup = some reply at found
  change rows.findSome? lookup = some reply
  simp only [whole, List.findSome?_append, preNo, earlierNo, found, Option.none_or, Option.some_or]

end TwoTapes.TrailingInput
