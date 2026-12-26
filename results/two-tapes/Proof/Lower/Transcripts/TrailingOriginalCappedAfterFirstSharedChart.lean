module

public import TrailingOriginalCappedAfterFirstPaidParentSlice
public import TrailingOriginalMeasuredSharedWorkPatch
public import TrailingOriginalRoundedChildChart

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

/-- The authentic capped after-first child uses one real parent
strip and a finite actual sibling-overlap patch on the very same
fixed table, literal query, original initial state and observed run.
There are no caller-supplied chart/witness or second observations. -/
theorem trailing_original_capped_after_first_has_shared_work_chart
    {p κ N b H : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K q D β den : Nat) (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat)
    (errorCap : Fin H → Nat) (initial : ReplayState p Q Sym)
    (hQ : 0 < q) (hD : 0 < D) (zero : initial.header.ordinal = 0)
    (queryWidth : b ^ H * (4 * q) = N) (covered : N + N ≤ T) (v : Parent b H) (j : Fin b)
    (hit : trailingOriginalCappedCheapNoncrossing M coins T K q D β den words global errorCap initial v j)
    (mode : trailingOriginalCappedConsultCase M coins T K q words global initial v j = some .afterFirst) :
    let source := paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q))
    let width := childWidth b H (4 * q) v.1
    let root := parentStart b H (4 * q) N v
    let lo := root + j.val * width
    let radius := D * width
    ∃ (last : TrailingState p Q Sym (StoreTuple κ))
      (rows : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool)))
      (observed : runTrailingToReply M source coins T K (trailingInitial initial) = some (last, rows)),
      let measured := trailingOriginalMeasuredVisits M source coins T K observed
      let paid := TwoTapes.LowerOverlap.siblingOverlap measured b H (4 * q) N v j
      ∃ (parent entry endState : TrailingState p Q Sym (StoreTuple κ))
        (preroot earlier body after : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool)))
        (key : Fin p → Fin (2 * b + 3)),
        let origin (i : Fin p) := trailingOriginalStripLeft (b := b) radius (parent.work.header.heads i) (key i)
        runTrailingToReply M source coins root K (trailingInitial initial) = some (parent, preroot) ∧
        runTrailingToReply M source coins lo (K - preroot.length) parent = some (entry, earlier) ∧
        runTrailingToReply M source coins (lo + width) (K - preroot.length - earlier.length) entry =
          some (endState, body) ∧
        rows = preroot ++ (earlier ++ (body ++ after)) ∧
        body.length ≤ radius ∧ N ≤ entry.cursor ∧
        (∀ row ∈ body, ∀ seen : LatchedInput (StoreTuple κ), row.consulted = some seen →
          entry.cursor ≤ seen.position ∧ seen.position < entry.cursor + radius) ∧
        ((4 * den) * (p * β + 1)) * paid.card ≤ width ∧
        (∀ i : Fin p, ∃ offset : Fin (3 * radius + 1),
          entry.work.header.heads i = (offset.val : Int) + origin i) ∧
        (∀ report ∈ body, ∀ i : Fin p, ∃ offset : Fin (3 * radius + 1),
          report.workHeadsBefore i = (offset.val : Int) + origin i) ∧
        Agrees (trailingOriginalReportWorkFootprint body)
          ⟨entry.work.header, trailingOriginalApplySharedWorkPatch parent.work.tape paid
            (fun c => entry.work.tape c.val)⟩ entry.work := by
  intro source width root lo radius
  obtain ⟨last, rows, observed, parent, entry, endState, preroot, earlier, body, after,
      atParent, toEntry, inChild, _, joined, _, earlierPaid, bodyPaid, loadingOver, span⟩ :=
    trailing_original_capped_after_first_has_paid_parent_and_child_slices M coins T K q D β den
      words global errorCap initial zero queryWidth covered v j hit mode
  have rootsCovered := original_late_child_end_covered (4 * q) T queryWidth covered v j
  have startsBefore : (trailingInitial (Cmd := StoreTuple κ) initial).work.header.ordinal ≤ root := by
    change initial.header.ordinal ≤ root
    rw [zero]
    exact Nat.zero_le _
  obtain ⟨patchParent, patchEntry, patchEnd, patchPre, patchEarlier, patchBody, patchAfter,
      foundParent, foundEntry, foundChild, _, patched⟩ :=
    trailing_original_observed_shared_patch_covers_child_scans M source coins T K (4 * q) N observed
      v j startsBefore rootsCovered
  have sameRoot : (patchParent, patchPre) = (parent, preroot) :=
    Option.some.inj (foundParent.symm.trans atParent)
  have sameParent : patchParent = parent := congrArg Prod.fst sameRoot
  have samePre : patchPre = preroot := congrArg Prod.snd sameRoot
  subst patchParent
  subst patchPre
  have sameChildStart : (patchEntry, patchEarlier) = (entry, earlier) :=
    Option.some.inj (foundEntry.symm.trans toEntry)
  have sameEntry : patchEntry = entry := congrArg Prod.fst sameChildStart
  have sameEarlier : patchEarlier = earlier := congrArg Prod.snd sameChildStart
  subst patchEntry
  subst patchEarlier
  have childRun : runTrailingToReply M source coins (lo + width) (K - preroot.length - earlier.length) entry =
      some (endState, body) := by
    rw [Nat.sub_sub, ← List.length_append]
    exact inChild
  have sameBody : (patchEnd, patchBody) = (endState, body) :=
    Option.some.inj (foundChild.symm.trans childRun)
  have sameBodyRows : patchBody = body := congrArg Prod.snd sameBody
  subst patchBody
  have arity : 0 < b := Nat.zero_lt_of_lt j.isLt
  have leafPos : 0 < 4 * q := by omega
  have widthPos : 0 < width := by
    change 0 < b ^ (H - (v.1.val + 1)) * (4 * q)
    exact Nat.mul_pos (Nat.pow_pos arity) leafPos
  have radiusPos : 0 < radius := Nat.mul_pos hD widthPos
  obtain ⟨key, headInside, allScans⟩ := trailing_original_actual_child_has_parent_relative_chart
    M source coins b radius lo (lo + width) (K - preroot.length)
    (K - preroot.length - earlier.length) radiusPos toEntry childRun earlierPaid bodyPaid
  let measured := trailingOriginalMeasuredVisits M source coins T K observed
  let paid := TwoTapes.LowerOverlap.siblingOverlap measured b H (4 * q) N v j
  have overlapPay : ((4 * den) * (p * β + 1)) * paid.card ≤ width := by
    obtain ⟨actualLast, actualRows, actualObserved, physical⟩ := hit
    have sameWhole : (actualLast, actualRows) = (last, rows) :=
      Option.some.inj (actualObserved.symm.trans observed)
    have lastEq : actualLast = last := congrArg Prod.fst sameWhole
    have rowsEq : actualRows = rows := congrArg Prod.snd sameWhole
    subst actualLast
    subst actualRows
    exact physical.2.2.2
  refine ⟨last, rows, observed, parent, entry, endState, preroot, earlier, body, after, key,
    atParent, toEntry, childRun, joined, bodyPaid, loadingOver, span, overlapPay, ?_, ?_, patched⟩
  · intro i
    obtain ⟨offset, position⟩ := headInside i
    exact ⟨offset, position.trans (Int.add_comm _ _)⟩
  · intro report mem i
    obtain ⟨offset, position, _⟩ := allScans report mem i
    exact ⟨offset, position.trans (Int.add_comm _ _)⟩

end TwoTapes.TrailingInput
