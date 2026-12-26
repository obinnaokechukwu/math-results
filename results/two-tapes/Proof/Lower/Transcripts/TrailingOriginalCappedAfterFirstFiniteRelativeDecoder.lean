module

public import TrailingOriginalCappedAuthenticNoncrossing
public import TrailingOriginalRoundedChildChart
public import TrailingOriginalLateClippedQueryAdvice
public import TrailingOriginalFinitePatchedWorkReplay
public import TrailingObservedAbsoluteReply
public import TrailingOriginalInheritedLatchTag

import TrailingOriginalCappedAfterFirstSharedChart
import TrailingOriginalLateFiniteInputsAndWork

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource

/-- The actual original machine run from the late finite data only.
The chosen cut, table and physical radius are fixed, as are the
parent's described symbol strip and the supplied relative symbols.
There is no original full word/source, absolute work address,
unbounded cursor, or original remaining-fuel argument. -/
def trailingOriginalFiniteAfterFirstChild
    {p κ : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (N T leaf leaves radius lo width : Nat)
    (frame : Fin p → Fin (3 * radius + 1) → Sym)
    (mask : Finset (TrailingOriginalLocalWorkCell p (3 * radius + 1)))
    (values : {c : TrailingOriginalLocalWorkCell p (3 * radius + 1) // c ∈ mask} → Sym)
    (control : Q) (heads : Fin p → Fin (3 * radius + 1))
    (cursor : Fin (T + 1)) (old : Option (StoreTuple κ))
    (profile : Fin (trailingOriginalLateProfileSize N leaf leaves cursor.val radius) → Fin κ → Nat) :
    Option (TrailingState p Q Sym (StoreTuple κ) × List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))) :=
  runTrailingToReply M (trailingOriginalLateProfileCommands N T leaf leaves cursor.val radius profile)
    coins (lo + width) radius
    ⟨⟨⟨control, fun i => ((heads i).val : Int), lo, 0⟩,
      trailingOriginalReadPatchedStrip frame mask values⟩, cursor.val, trailingOriginalCanonicalOldLatch old⟩

private theorem original_reply_lookup_ignores_irrelevant_report_fields
    {p : Nat} {Cmd Reply : Type}
    (rows : List (TrailingReport p Cmd Reply)) (ordinal : Nat)
    (f : TrailingReport p Cmd Reply → TrailingReport p Cmd Reply)
    (sameOrdinal : ∀ row, (f row).ordinalBefore = row.ordinalBefore)
    (sameReply : ∀ row, (f row).reply = row.reply) :
    trailingAbsoluteReplyAt (rows.map f) ordinal = trailingAbsoluteReplyAt rows ordinal := by
  unfold trailingAbsoluteReplyAt
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [List.map_cons, List.findSome?_cons, sameOrdinal row, sameReply row, ih]

/-- The literal after-first capped physical success gives a genuine
finite relative execution for the *same* selected child on the *same*
fixed original coin table. Its absolute whole selected replies are
exactly the original replies, never an overwritten default. The
packet still has typed components; this theorem does not price their
bit serialization or prove a probability/rareness bound. -/
theorem trailing_original_capped_after_first_finite_relative_decoder
    {p κ N b H : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K q D β den : Nat) (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat)
    (errorCap : Fin H → Nat) (initial : ReplayState p Q Sym)
    (hQ : 0 < q) (hD : 0 < D) (zero : initial.header.ordinal = 0)
    (queryWidth : b ^ H * (4 * q) = N) (covered : N + N ≤ T) (v : Parent b H) (j : Fin b)
    (blank : Sym)
    (hit : trailingOriginalCappedCheapNoncrossing M coins T K q D β den words global errorCap initial v j)
    (mode : trailingOriginalCappedConsultCase M coins T K q words global initial v j = some .afterFirst) :
    let source := paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q))
    let width := childWidth b H (4 * q) v.1
    let root := parentStart b H (4 * q) N v
    let lo := root + j.val * width
    let radius := D * width
    ∃ (final : TrailingState p Q Sym (StoreTuple κ))
      (rows : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool)))
      (observed : runTrailingToReply M source coins T K (trailingInitial initial) = some (final, rows)),
      let measured := trailingOriginalMeasuredVisits M source coins T K observed
      let paid := TwoTapes.LowerOverlap.siblingOverlap measured b H (4 * q) N v j
      ∃ (parent entry out : TrailingState p Q Sym (StoreTuple κ))
        (past earlier body after : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool)))
        (key : Fin p → Fin (2 * b + 3)) (heads : Fin p → Fin (3 * radius + 1)),
        let origin (i : Fin p) := trailingOriginalStripLeft (b := b) radius (parent.work.header.heads i) (key i)
        let frame (i : Fin p) (k : Fin (3 * radius + 1)) :=
          (parent.work.tape (trailingOriginalAbsoluteStripCell origin (i, k))).getD blank
        let mask := trailingOriginalLocalOverlapMask (width := 3 * radius + 1) origin paid
        let values (c : {c : TrailingOriginalLocalWorkCell p (3 * radius + 1) // c ∈ mask}) :=
          (entry.work.tape (trailingOriginalAbsoluteStripCell origin c.val)).getD blank
        let cursor : Fin (T + 1) := ⟨min entry.cursor T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
        let profile := trailingOriginalLateProfile N (4 * q) (b ^ H) cursor.val radius global
        runTrailingToReply M source coins root K (trailingInitial initial) = some (parent, past) ∧
        runTrailingToReply M source coins lo (K - past.length) parent = some (entry, earlier) ∧
        runTrailingToReply M source coins (lo + width) (K - past.length - earlier.length) entry =
          some (out, body) ∧ rows = past ++ (earlier ++ (body ++ after)) ∧
        ((4 * den) * (p * β + 1)) * paid.card ≤ width ∧
        mask.card ≤ paid.card ∧
        trailingOriginalLateProfileSize N (4 * q) (b ^ H) cursor.val radius ≤ radius / (4 * q) + 2 ∧
        ∃ decoded replay,
          trailingOriginalFiniteAfterFirstChild M coins N T (4 * q) (b ^ H) radius lo width
            frame mask values entry.work.header.control heads cursor
            (entry.latch.map (fun x => x.symbol)) profile = some (decoded, replay) ∧
          ∀ a, trailingAbsoluteReplyAt replay a = trailingAbsoluteReplyAt body a := by
  intro source width root lo radius
  obtain ⟨final, rows, obs, parent, entry, out, past, earlier, body, after, key,
    atParent, toEntry, inChild, whole, paidWork, afterLoad, span, overlap, headIn, chart, patch⟩ :=
    trailing_original_capped_after_first_has_shared_work_chart M coins T K q D β den words global
      errorCap initial hQ hD zero queryWidth covered v j hit mode
  let measured := trailingOriginalMeasuredVisits M source coins T K obs
  let paid := TwoTapes.LowerOverlap.siblingOverlap measured b H (4 * q) N v j
  let origin (i : Fin p) := trailingOriginalStripLeft (b := b) radius (parent.work.header.heads i) (key i)
  let heads (i : Fin p) : Fin (3 * radius + 1) := Classical.choose (headIn i)
  have headsEq : (fun i : Fin p => entry.work.header.heads i - origin i) =
      fun i => ((heads i).val : Int) := by
    funext i
    have same : entry.work.header.heads i = ((heads i).val : Int) + origin i :=
      Classical.choose_spec (headIn i)
    omega
  have parentOrdinal : parent.work.header.ordinal = root :=
    (trailing_observed_reply_cut_clock M source coins root K atParent).1
  have entryOrdinal : entry.work.header.ordinal = lo :=
    (trailing_observed_reply_cut_clock M source coins lo (K - past.length) toEntry).1
  have leafPos : 0 < 4 * q := by omega
  have bPos : 0 < b := Nat.zero_lt_of_lt j.isLt
  have widthPos : 0 < width := by
    change 0 < b ^ (H - (v.1.val + 1)) * (4 * q)
    exact Nat.mul_pos (Nat.pow_pos bPos) leafPos
  have rootPos : 0 < root := by
    have Npos : 0 < N := by
      rw [← queryWidth]
      exact Nat.mul_pos (Nat.pow_pos bPos) leafPos
    change 0 < N + v.2.val * (b * width)
    omega
  have entryReset : entry.work.header.nextCoin = 0 := by
    by_cases siblingZero : j.val = 0
    · have sameCut : lo = root := by simp [lo, siblingZero]
      have atEntryAlready : parent.work.header.ordinal = lo := parentOrdinal.trans sameCut.symm
      have immediate : runTrailingToReply M source coins lo (K - past.length) parent = some (parent, []) := by
        cases (K - past.length) <;> simp [runTrailingToReply, atEntryAlready]
      have same : parent = entry := congrArg Prod.fst (Option.some.inj (immediate.symm.trans toEntry))
      have below : (trailingInitial (Cmd := StoreTuple κ) initial).work.header.ordinal < root := by
        change initial.header.ordinal < root
        rw [zero]
        exact rootPos
      rw [← same]
      exact trailing_original_fresh_reply_cut_has_zero_coin_index M source coins root K below atParent
    · have below : parent.work.header.ordinal < lo := by
        change parent.work.header.ordinal < root + j.val * width
        have shifted : 0 < j.val * width := Nat.mul_pos (Nat.zero_lt_of_ne_zero siblingZero) widthPos
        rw [parentOrdinal]
        omega
      exact trailing_original_fresh_reply_cut_has_zero_coin_index M source coins lo
        (K - past.length) below toEntry
  let cursor : Fin (T + 1) := ⟨min entry.cursor T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  let profile := trailingOriginalLateProfile N (4 * q) (b ^ H) cursor.val radius global
  let shortSource := trailingOriginalLateProfileCommands N T (4 * q) (b ^ H) cursor.val radius profile
  let frame (i : Fin p) (k : Fin (3 * radius + 1)) :=
    (parent.work.tape (trailingOriginalAbsoluteStripCell origin (i, k))).getD blank
  let mask := trailingOriginalLocalOverlapMask (width := 3 * radius + 1) origin paid
  let values (c : {c : TrailingOriginalLocalWorkCell p (3 * radius + 1) // c ∈ mask}) :=
    (entry.work.tape (trailingOriginalAbsoluteStripCell origin c.val)).getD blank
  let relative := trailingOriginalRebaseState origin entry
  let decodedStart := { relative with cursor := cursor.val, work := { relative.work with tape := trailingOriginalReadPatchedStrip frame mask values } }
  obtain ⟨beforeRetag, replay, joint, sameRows, profilePay, patchPay⟩ :=
    trailing_original_actual_child_joint_finite_replay M coins T (4 * q) (b ^ H) radius
      (lo + width) (K - past.length - earlier.length) leafPos queryWidth words global origin blank
      parent.work.tape paid inChild paidWork afterLoad span chart patch
  change runTrailingToReply M shortSource coins (lo + width) radius decodedStart =
    some (beforeRetag, replay) at joint
  let old := entry.latch.map (fun x => x.symbol)
  have sameLatch : (trailingOriginalCanonicalOldLatch old).map (fun x => x.symbol) =
      decodedStart.latch.map (fun x => x.symbol) :=
    trailing_original_canonical_old_latch_symbol old
  obtain ⟨decoded, actualTrace, _, _⟩ := trailing_original_run_ignores_inherited_latch_position
    M shortSource coins (lo + width) radius (trailingOriginalCanonicalOldLatch old) sameLatch joint
  have headerEq : decodedStart.work.header =
      (⟨entry.work.header.control, fun i => ((heads i).val : Int), lo, 0⟩ : Header p Q) := by
    change (Header.mk entry.work.header.control
      (fun i => entry.work.header.heads i - origin i)
      entry.work.header.ordinal entry.work.header.nextCoin) = _
    rw [headsEq, entryOrdinal, entryReset]
  have actualDecoder : trailingOriginalFiniteAfterFirstChild M coins N T (4 * q) (b ^ H) radius lo width
      frame mask values entry.work.header.control heads cursor old profile = some (decoded, replay) := by
    have startEq : { decodedStart with latch := trailingOriginalCanonicalOldLatch old } =
        (⟨⟨⟨entry.work.header.control, fun i => ((heads i).val : Int), lo, 0⟩,
          trailingOriginalReadPatchedStrip frame mask values⟩,
          cursor.val, trailingOriginalCanonicalOldLatch old⟩ :
          TrailingState p Q Sym (StoreTuple κ)) := by
      change (⟨⟨decodedStart.work.header, trailingOriginalReadPatchedStrip frame mask values⟩,
        cursor.val, trailingOriginalCanonicalOldLatch old⟩ : TrailingState p Q Sym (StoreTuple κ)) = _
      rw [headerEq]
    rw [startEq] at actualTrace
    exact actualTrace
  refine ⟨final, rows, obs, parent, entry, out, past, earlier, body, after, key, heads,
    atParent, toEntry, inChild, whole, overlap, patchPay, profilePay, decoded, replay, actualDecoder, ?_⟩
  intro ordinal
  calc
    trailingAbsoluteReplyAt replay ordinal =
        trailingAbsoluteReplyAt (replay.map trailingOriginalForgetReportCursor) ordinal :=
      (original_reply_lookup_ignores_irrelevant_report_fields replay ordinal
        trailingOriginalForgetReportCursor (fun _ => rfl) (fun _ => rfl)).symm
    _ = trailingAbsoluteReplyAt ((body.map (trailingOriginalRebaseReport origin)).map
        trailingOriginalForgetReportCursor) ordinal :=
      congrArg (fun rs => trailingAbsoluteReplyAt rs ordinal) sameRows
    _ = trailingAbsoluteReplyAt (body.map (trailingOriginalRebaseReport origin)) ordinal :=
      original_reply_lookup_ignores_irrelevant_report_fields _ ordinal
        trailingOriginalForgetReportCursor (fun _ => rfl) (fun _ => rfl)
    _ = trailingAbsoluteReplyAt body ordinal :=
      original_reply_lookup_ignores_irrelevant_report_fields body ordinal
        (trailingOriginalRebaseReport origin) (fun _ => rfl) (fun _ => rfl)

end TwoTapes.TrailingInput
