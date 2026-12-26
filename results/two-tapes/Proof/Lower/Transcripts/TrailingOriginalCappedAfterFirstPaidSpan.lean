module

public import TrailingOriginalObservedCutResume
public import TrailingOriginalCappedAuthenticNoncrossing

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource

private theorem original_late_child_end_covered {b H N : Nat}
    (leaf T : Nat) (queryWidth : b ^ H * leaf = N) (covered : N + N ≤ T)
    (v : Parent b H) (j : Fin b) :
    parentStart b H leaf N v + j.val * childWidth b H leaf v.1 +
      childWidth b H leaf v.1 ≤ T := by
  let w := childWidth b H leaf v.1
  have level : b ^ v.1.val * (b * w) = N :=
    (exact_level_query_width b H leaf v.1).trans queryWidth
  have child : j.val * w + w ≤ b * w := by
    calc
      _ = (j.val + 1) * w := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ b * w := Nat.mul_le_mul_right w (Nat.succ_le_of_lt j.isLt)
  change (N + v.2.val * (b * w)) + j.val * w + w ≤ T
  calc
    _ = N + (v.2.val * (b * w) + (j.val * w + w)) := by ac_rfl
    _ ≤ N + (v.2.val * (b * w) + b * w) :=
      Nat.add_le_add_left (Nat.add_le_add_left child _) _
    _ = N + (v.2.val + 1) * (b * w) := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ N + b ^ v.1.val * (b * w) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt v.2.isLt)) _
    _ ≤ T := by rw [level]; exact covered

private theorem original_cut_count_partition
    {p : Nat} {Cmd Reply : Type} (before body after : List (TrailingReport p Cmd Reply))
    (lo hi : Nat) (width : lo ≤ hi)
    (beforeLo : ∀ r ∈ before, r.ordinalBefore < lo)
    (bodyLo : ∀ r ∈ body, lo ≤ r.ordinalBefore)
    (bodyHi : ∀ r ∈ body, r.ordinalBefore < hi)
    (afterHi : ∀ r ∈ after, hi ≤ r.ordinalBefore) :
    trailingOriginalReplyCutTime (before ++ (body ++ after)) lo = before.length ∧
    trailingOriginalReplyCutTime (before ++ (body ++ after)) hi =
      before.length + body.length := by
  have allBeforeLo : before.countP (fun r => decide (r.ordinalBefore < lo)) = before.length :=
    List.countP_eq_length.mpr (fun r member => decide_eq_true (beforeLo r member))
  have allBeforeHi : before.countP (fun r => decide (r.ordinalBefore < hi)) = before.length :=
    List.countP_eq_length.mpr (fun r member => decide_eq_true (Nat.lt_of_lt_of_le (beforeLo r member) width))
  have noBodyLo : body.countP (fun r => decide (r.ordinalBefore < lo)) = 0 :=
    List.countP_eq_zero.mpr (fun r member bad => (Nat.not_lt_of_ge (bodyLo r member)) (of_decide_eq_true bad))
  have allBodyHi : body.countP (fun r => decide (r.ordinalBefore < hi)) = body.length :=
    List.countP_eq_length.mpr (fun r member => decide_eq_true (bodyHi r member))
  have noAfterLo : after.countP (fun r => decide (r.ordinalBefore < lo)) = 0 :=
    List.countP_eq_zero.mpr (fun r member bad =>
      (Nat.not_lt_of_ge (Nat.le_trans width (afterHi r member))) (of_decide_eq_true bad))
  have noAfterHi : after.countP (fun r => decide (r.ordinalBefore < hi)) = 0 :=
    List.countP_eq_zero.mpr (fun r member bad => (Nat.not_lt_of_ge (afterHi r member)) (of_decide_eq_true bad))
  constructor
  · simp only [trailingOriginalReplyCutTime, List.countP_append,
      allBeforeLo, noBodyLo, noAfterLo, Nat.add_zero]
  · simp only [trailingOriginalReplyCutTime, List.countP_append,
      allBeforeHi, allBodyHi, noAfterHi, Nat.add_zero]

/-- In the actual late capped event the child is a real same-fuel continuation.
Its report length is the charged physical child time. The authentic prior
query read excludes all new load-position consultations in this child. -/
theorem trailing_original_capped_after_first_has_paid_child_span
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
    let lo := parentStart b H (4 * q) N v + j.val * width
    ∃ (last : TrailingState p Q Sym (StoreTuple κ))
      (rows : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool)))
      (observed : runTrailingToReply M source coins T K (trailingInitial initial) = some (last, rows)),
      ∃ (entry endState : TrailingState p Q Sym (StoreTuple κ))
        (before body after : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))),
        runTrailingToReply M source coins lo K (trailingInitial initial) = some (entry, before) ∧
        runTrailingToReply M source coins (lo + width) (K - before.length) entry = some (endState, body) ∧
        runTrailingToReply M source coins T (K - before.length - body.length) endState = some (last, after) ∧
        rows = before ++ (body ++ after) ∧
        body.length = resourceChildTicks
          (TwoTapes.LowerOverlap.toReplyCuts (trailingOriginalMeasuredVisits M source coins T K observed))
          (4 * q) N v j ∧
        body.length ≤ D * width ∧ N ≤ entry.cursor ∧
        (∀ row ∈ body, ∀ seen : LatchedInput (StoreTuple κ), row.consulted = some seen →
          entry.cursor ≤ seen.position ∧ seen.position < entry.cursor + D * width) := by
  intro source width lo
  obtain ⟨last, rows, observed, physical⟩ := hit
  have classAt : trailingChildConsultCase N N lo (lo + width) rows = .afterFirst := by
    have mapped : (runTrailingToReply M source coins T K (trailingInitial initial)).map
        (fun result => trailingChildConsultCase N N lo (lo + width) result.2) = some .afterFirst := mode
    rw [show runTrailingToReply M source coins T K (trailingInitial initial) = some (last, rows)
      from observed, Option.map_some] at mapped
    exact Option.some.inj mapped
  have upper : lo + width ≤ T := original_late_child_end_covered (4 * q) T queryWidth covered v j
  have order : lo ≤ lo + width := Nat.le_add_right _ _
  have zeroLe : (trailingInitial (Cmd := StoreTuple κ) initial).work.header.ordinal ≤ lo := by
    change initial.header.ordinal ≤ lo
    rw [zero]
    exact Nat.zero_le _
  obtain ⟨entry, endState, before, body, after, pref, segment, remainder, partition, _⟩ :=
    trailing_original_observed_between_cuts_own_run M source coins T lo (lo + width) K
      ⟨zeroLe, order, upper⟩ observed
  have prefixClock := trailing_observed_reply_cut_clock M source coins lo K pref
  have bodyClock := trailing_observed_reply_cut_clock M source coins (lo + width) (K - before.length) segment
  have afterClock := trailing_observed_reply_cut_clock M source coins T
    (K - before.length - body.length) remainder
  have allBefore (r : TrailingReport p (StoreTuple κ) (Fin κ → Bool)) (hr : r ∈ before) :
      r.ordinalBefore < lo := (prefixClock.2.2 r hr).2.1
  have bodyFrom (r : TrailingReport p (StoreTuple κ) (Fin κ → Bool)) (hr : r ∈ body) :
      lo ≤ r.ordinalBefore := by
    rw [← prefixClock.1]
    exact (bodyClock.2.2 r hr).1
  have bodyUntil (r : TrailingReport p (StoreTuple κ) (Fin κ → Bool)) (hr : r ∈ body) :
      r.ordinalBefore < lo + width := (bodyClock.2.2 r hr).2.1
  have afterFrom (r : TrailingReport p (StoreTuple κ) (Fin κ → Bool)) (hr : r ∈ after) :
      lo + width ≤ r.ordinalBefore := by
    rw [← bodyClock.1]
    exact (afterClock.2.2 r hr).1
  have counts := original_cut_count_partition before body after lo (lo + width)
      order allBefore bodyFrom bodyUntil afterFrom
  let measured := trailingOriginalMeasuredVisits M source coins T K observed
  let cuts := TwoTapes.LowerOverlap.toReplyCuts measured
  let overlap := TwoTapes.LowerOverlap.actualResourceOverlap measured b H (4 * q) N
  have loCut : cuts.cut lo = trailingOriginalReplyCutTime rows lo :=
    trailing_original_measured_visits_cut M source coins T K observed lo
  have hiCut : cuts.cut (lo + width) = trailingOriginalReplyCutTime rows (lo + width) :=
    trailing_original_measured_visits_cut M source coins T K observed (lo + width)
  have time : resourceChildTicks cuts (4 * q) N v j = body.length := by
    change cuts.cut (parentStart b H (4 * q) N v + (j.val + 1) * width) -
      cuts.cut lo = body.length
    rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
    change cuts.cut (lo + width) - cuts.cut lo = body.length
    rw [loCut, hiCut, partition, counts.1, counts.2]
    exact Nat.add_sub_cancel_left _ _
  have paid : threeCheap cuts (4 * q) N D ((4 * den) * (p * β + 1)) overlap v j :=
    physical.2
  have bodyBound : body.length ≤ D * width := by
    rw [← time]
    exact paid.2.1
  have prior : observedTrailingQueryBefore N N lo rows :=
    (actual_trailing_child_consultation_split M source coins T K N N lo (lo + width)
      initial zero ⟨order, upper⟩ observed).2.1.mp classAt
  obtain ⟨old, inWhole, queryRead, beforeLo⟩ := prior
  have earlier : old ∈ before := by
    rw [partition] at inWhole
    rcases List.mem_append.mp inWhole with inPrefix | other
    · exact inPrefix
    · rcases List.mem_append.mp other with inBody | inTail
      · exact False.elim ((Nat.not_lt_of_ge (bodyFrom old inBody)) beforeLo)
      · exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans order (afterFrom old inTail))) beforeLo)
  have loadingOver : N ≤ entry.cursor := by
    cases read : old.consulted with
    | none => simp [trailingQueryConsultation, read] at queryRead
    | some seen =>
      have startsInQuery : N ≤ seen.position ∧ seen.position < N + N :=
        of_decide_eq_true (by simpa only [trailingQueryConsultation, read] using queryRead)
      have allRead := (trailing_original_observed_fresh_cursor_span M source coins lo K pref).2.2
      exact Nat.le_trans startsInQuery.1 (allRead old earlier seen read).2.2
  have clipped := (trailing_original_observed_fresh_cursor_span M source coins
    (lo + width) (K - before.length) segment).2.2
  refine ⟨last, rows, observed, entry, endState, before, body, after, pref, segment,
    remainder, partition, time.symm, bodyBound, loadingOver, ?_⟩
  intro report member seen read
  have real := clipped report member seen read
  exact ⟨real.1, Nat.lt_of_lt_of_le real.2.1 (Nat.add_le_add_left bodyBound _)⟩

end TwoTapes.TrailingInput
