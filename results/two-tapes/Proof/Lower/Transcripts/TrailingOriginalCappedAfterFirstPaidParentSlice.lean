module

public import TrailingOriginalCappedAfterFirstPaidSpan

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource

private theorem original_two_sided_trace_cut_count
    {p : Nat} {Cmd Reply : Type}
    (pref rest : List (TrailingReport p Cmd Reply)) (cut : Nat)
    (before : ∀ r ∈ pref, r.ordinalBefore < cut)
    (later : ∀ r ∈ rest, cut ≤ r.ordinalBefore) :
    trailingOriginalReplyCutTime (pref ++ rest) cut = pref.length := by
  have countBefore : pref.countP (fun r => decide (r.ordinalBefore < cut)) = pref.length :=
    List.countP_eq_length.mpr (fun r member => decide_eq_true (before r member))
  have countRest : rest.countP (fun r => decide (r.ordinalBefore < cut)) = 0 :=
    List.countP_eq_zero.mpr (fun r member bad => (Nat.not_lt_of_ge (later r member)) (of_decide_eq_true bad))
  simp only [trailingOriginalReplyCutTime, List.countP_append, countBefore, countRest, Nat.add_zero]

/-- On the actual same after-first capped hit, the late child and its
earlier siblings are the exact consecutive physical segments rooted at
the real parent-entry state. Their measured costs supply the two time
radii needed for the relative strip, on this same original input and
same fixed coin table, with no chosen replacement parent tape. -/
theorem trailing_original_capped_after_first_has_paid_parent_and_child_slices
    {p κ N b H : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K q D β den : Nat) (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat)
    (errorCap : Fin H → Nat) (initial : ReplayState p Q Sym)
    (zero : initial.header.ordinal = 0) (queryWidth : b ^ H * (4 * q) = N)
    (covered : N + N ≤ T) (v : Parent b H) (j : Fin b)
    (hit : trailingOriginalCappedCheapNoncrossing M coins T K q D β den words global errorCap initial v j)
    (mode : trailingOriginalCappedConsultCase M coins T K q words global initial v j = some .afterFirst) :
    let source := paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q))
    let width := childWidth b H (4 * q) v.1
    let root := parentStart b H (4 * q) N v
    let lo := root + j.val * width
    ∃ (last : TrailingState p Q Sym (StoreTuple κ))
      (rows : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool)))
      (observed : runTrailingToReply M source coins T K (trailingInitial initial) = some (last, rows)),
      ∃ (parent entry endState : TrailingState p Q Sym (StoreTuple κ))
        (preroot earlier body after : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))),
        runTrailingToReply M source coins root K (trailingInitial initial) = some (parent, preroot) ∧
        runTrailingToReply M source coins lo (K - preroot.length) parent = some (entry, earlier) ∧
        runTrailingToReply M source coins (lo + width) (K - (preroot ++ earlier).length) entry =
          some (endState, body) ∧
        runTrailingToReply M source coins T (K - (preroot ++ earlier).length - body.length) endState =
          some (last, after) ∧
        rows = preroot ++ (earlier ++ (body ++ after)) ∧
        earlier.length = resourceBeforeChildTicks
          (TwoTapes.LowerOverlap.toReplyCuts (trailingOriginalMeasuredVisits M source coins T K observed))
          (4 * q) N v j ∧
        earlier.length ≤ b * (D * width) ∧ body.length ≤ D * width ∧ N ≤ entry.cursor ∧
        (∀ row ∈ body, ∀ seen : LatchedInput (StoreTuple κ), row.consulted = some seen →
          entry.cursor ≤ seen.position ∧ seen.position < entry.cursor + D * width) := by
  intro source width root lo
  obtain ⟨last, rows, observed, entry, endState, head, body, after, atEntry, inChild, afterChild,
      joined, _, childBound, afterLoad, freshSpan⟩ :=
    trailing_original_capped_after_first_has_paid_child_span M coins T K q D β den words global
      errorCap initial zero queryWidth covered v j hit mode
  have rootle : root ≤ lo := Nat.le_add_right _ _
  have begins : (trailingInitial (Cmd := StoreTuple κ) initial).work.header.ordinal ≤ root := by
    change initial.header.ordinal ≤ root
    rw [zero]
    exact Nat.zero_le _
  obtain ⟨parent, preroot, earlier, atRoot, headEq, between, _⟩ :=
    trailing_original_observed_cut_retains_exact_tail M source coins lo root K
      ⟨begins, rootle⟩ atEntry
  have rootClock := trailing_observed_reply_cut_clock M source coins root K atRoot
  have entryClock := trailing_observed_reply_cut_clock M source coins lo K atEntry
  have preClock := trailing_observed_reply_cut_clock M source coins lo (K - preroot.length) between
  have childClock := trailing_observed_reply_cut_clock M source coins (lo + width)
    (K - head.length) inChild
  have endClock := trailing_observed_reply_cut_clock M source coins T
    (K - head.length - body.length) afterChild
  have beforeRoot (r : TrailingReport p (StoreTuple κ) (Fin κ → Bool)) (member : r ∈ preroot) :
      r.ordinalBefore < root := (rootClock.2.2 r member).2.1
  have beforeLo (r : TrailingReport p (StoreTuple κ) (Fin κ → Bool)) (member : r ∈ head) :
      r.ordinalBefore < lo := (entryClock.2.2 r member).2.1
  have earlierRoot (r : TrailingReport p (StoreTuple κ) (Fin κ → Bool)) (member : r ∈ earlier) :
      root ≤ r.ordinalBefore := by
    rw [← rootClock.1]
    exact (preClock.2.2 r member).1
  have childLo (r : TrailingReport p (StoreTuple κ) (Fin κ → Bool)) (member : r ∈ body) :
      lo ≤ r.ordinalBefore := by
    rw [← entryClock.1]
    exact (childClock.2.2 r member).1
  have afterLo (r : TrailingReport p (StoreTuple κ) (Fin κ → Bool)) (member : r ∈ after) :
      lo ≤ r.ordinalBefore := by
    have afterHi : lo + width ≤ r.ordinalBefore := by
      rw [← childClock.1]
      exact (endClock.2.2 r member).1
    exact Nat.le_trans (Nat.le_add_right _ _) afterHi
  have rootJoined : rows = preroot ++ (earlier ++ (body ++ after)) := by
    rw [joined, headEq, List.append_assoc]
  have countedRoot : trailingOriginalReplyCutTime rows root = preroot.length := by
    rw [rootJoined]
    refine original_two_sided_trace_cut_count preroot (earlier ++ (body ++ after)) root beforeRoot ?_
    intro r seen
    rcases List.mem_append.mp seen with inEarlier | restSeen
    · exact earlierRoot r inEarlier
    · rcases List.mem_append.mp restSeen with inBody | inAfter
      · exact Nat.le_trans rootle (childLo r inBody)
      · exact Nat.le_trans rootle (afterLo r inAfter)
  have countedLo : trailingOriginalReplyCutTime rows lo = head.length := by
    rw [joined]
    refine original_two_sided_trace_cut_count head (body ++ after) lo beforeLo ?_
    intro r seen
    rcases List.mem_append.mp seen with inBody | inAfter
    · exact childLo r inBody
    · exact afterLo r inAfter
  let measured := trailingOriginalMeasuredVisits M source coins T K observed
  let cuts := TwoTapes.LowerOverlap.toReplyCuts measured
  let overlap := TwoTapes.LowerOverlap.actualResourceOverlap measured b H (4 * q) N
  have rootCut : cuts.cut root = trailingOriginalReplyCutTime rows root :=
    trailing_original_measured_visits_cut M source coins T K observed root
  have childCut : cuts.cut lo = trailingOriginalReplyCutTime rows lo :=
    trailing_original_measured_visits_cut M source coins T K observed lo
  have earlierPaid : resourceBeforeChildTicks cuts (4 * q) N v j = earlier.length := by
    change cuts.cut lo - cuts.cut root = earlier.length
    rw [childCut, rootCut, countedLo, countedRoot, headEq, List.length_append]
    exact Nat.add_sub_cancel_left _ _
  have cheap : threeCheap cuts (4 * q) N D ((4 * den) * (p * β + 1)) overlap v j := by
    obtain ⟨originalLast, originalRows, originalObservation, originalPhysical⟩ := hit
    have same : (originalLast, originalRows) = (last, rows) :=
      Option.some.inj (originalObservation.symm.trans observed)
    have endEq : originalLast = last := congrArg Prod.fst same
    have rowsEq : originalRows = rows := congrArg Prod.snd same
    subst originalLast
    subst originalRows
    exact originalPhysical.2
  have earlierBound : earlier.length ≤ b * (D * width) := by
    have pay := Nat.le_trans (before_child_ticks_le_parent_ticks cuts (4 * q) N v j) cheap.1
    calc
      earlier.length = resourceBeforeChildTicks cuts (4 * q) N v j := earlierPaid.symm
      _ ≤ D * (b * width) := pay
      _ = b * (D * width) := by ac_rfl
  refine ⟨last, rows, observed, parent, entry, endState, preroot, earlier, body, after,
    atRoot, between, ?_, ?_, rootJoined, earlierPaid.symm, earlierBound, childBound, afterLoad, freshSpan⟩
  · rw [← headEq]
    exact inChild
  · rw [← headEq]
    exact afterChild

end TwoTapes.TrailingInput
