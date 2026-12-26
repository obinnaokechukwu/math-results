module

public import TrailingOriginalBeforeFirstReferenceReplay
public import TrailingOriginalGrossAccuracyRow

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- The early decoder's literal full selected tuples come from the
actual run through the child end on the fixed reference query. Their
selected old ordinals all belong to that completed original prefix, so
a missing default is never used in this equality. -/
theorem trailing_original_before_first_selected_tuples_replay_reference
    {p κ N : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool))
    (coins : CoinTable) (T horizon fuel lo width q : Nat)
    (words : Fin κ → Fin N → Bool) (query reference : Nat → QueryTuple κ)
    (initial : ReplayState p Q Sym) (zero : initial.header.ordinal = 0)
    (covered : lo + width ≤ horizon)
    {finish : TrailingState p Q Sym (StoreTuple κ)}
    {rows : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))}
    (observed : runTrailingToReply M (paperBinaryStoreCommands N T words query)
      coins horizon fuel (trailingInitial initial) = some (finish, rows))
    (beforeFirst : trailingChildConsultCase N N lo (lo + width) rows = .beforeFirst) :
    ∃ (mid : TrailingState p Q Sym (StoreTuple κ))
       (before : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))),
      runTrailingToReply M (paperBinaryStoreCommands N T words reference)
        coins (lo + width) fuel (trailingInitial initial) = some (mid, before) ∧
      beforeQueryActualWholeTuples lo q (width / 64) rows =
        beforeQueryActualWholeTuples lo q (width / 64) before := by
  obtain ⟨mid, before, after, whole, observedBefore, fixedReference⟩ :=
    trailing_original_before_first_child_reference_replay M coins T horizon fuel lo (lo + width)
      words query reference initial zero ⟨Nat.le_add_right _ _, covered⟩ observed beforeFirst
  refine ⟨mid, before, fixedReference, ?_⟩
  funext rank
  let ordinal := trailingSelectedAbsoluteOrdinal lo q (width / 64) rank
  have under : ordinal < lo + width :=
    trailing_selected_absolute_inside_covered_child lo width q (lo + width) (Nat.le_refl _) rank
  have above : (trailingInitial (Cmd := StoreTuple κ) initial).work.header.ordinal ≤ ordinal := by
    change initial.header.ordinal ≤ ordinal
    rw [zero]
    exact Nat.zero_le _
  obtain ⟨reply, found⟩ := actual_trailing_completed_ordinal_has_reply M
    (paperBinaryStoreCommands N T words query) coins (lo + width) fuel ordinal
    ⟨above, under⟩ observedBefore
  have foundFull : trailingAbsoluteReplyAt rows ordinal = some reply := by
    rw [whole]
    change (before ++ after).findSome?
      (fun row => if row.ordinalBefore = ordinal then row.reply else none) = some reply
    change before.findSome? (fun row => if row.ordinalBefore = ordinal then row.reply else none) =
      some reply at found
    rw [List.findSome?_append, found] <;> rfl
  change (trailingAbsoluteReplyAt rows ordinal).getD (fun _ => false) =
    (trailingAbsoluteReplyAt before ordinal).getD (fun _ => false)
  rw [foundFull, found]

end TwoTapes.TrailingInput
