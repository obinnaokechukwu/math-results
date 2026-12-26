module

public import TrailingOriginalCappedAfterFirstFiniteRelativeDecoder
public import TrailingOriginalLateRelativeSelectedGuess
import TrailingOriginalChildWholeReplySelection

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.DecoderWindowCore

/-- Attach genuine selected guesses to the exact actual physical after-first
execution. The selected replies really occur in the physical child, are
the same whole replies selected on the original full trace, and are
retained as the original per-coordinate proposals. The original gross
whole-tuple accuracy is kept on that very trace. Neither binary advice
length nor the true triangular word offsets are asserted in this step. -/
theorem trailing_original_capped_after_first_same_run_selected_guesses
    {p κ N b H : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K q D β den : Nat) (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat)
    (errorCap : Fin H → Nat) (initial : ReplayState p Q Sym)
    (hQ : 0 < q) (hD : 0 < D) (zero : initial.header.ordinal = 0)
    (leafDiv : 64 ∣ 4 * q) (populationLower : ∀ l i, q ≤ global l i)
    (queryWidth : b ^ H * (4 * q) = N) (covered : N + N ≤ T) (v : Parent b H) (j : Fin b)
    (blank : Sym)
    (hit : trailingOriginalCappedCheapNoncrossing M coins T K q D β den words global errorCap initial v j)
    (mode : trailingOriginalCappedConsultCase M coins T K q words global initial v j = some .afterFirst) :
    let source := paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q))
    let width := childWidth b H (4 * q) v.1
    let root := parentStart b H (4 * q) N v
    let lo := root + j.val * width
    let radius := D * width
    let leafRows := b ^ (H - (v.1.val + 1))
    let first := v.2.val * (b * leafRows) + j.val * leafRows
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
          (∀ a, trailingAbsoluteReplyAt replay a = trailingAbsoluteReplyAt body a) ∧
          trailingObservedGrossAccurateChild q words global errorCap rows v j ∧
          ∀ i : Fin κ, ∃ guess : Guess (width / 16) (width / 64),
            trailingOriginalLateRelativeSelectedGuess width q lo leafRows
              (trailingOriginalLateOutputRows first leafRows global) replay i = some guess ∧
            ∀ k : Fin (width / 64),
              (guess.offsets k).val = sourcePopRank (sourceLeafCommand global N (4 * q))
                i lo (selectedStage q (width / 64) k) ∧
              guess.proposed k = beforeQueryActualWholeTuples lo q (width / 64) rows k i := by
  intro source width root lo radius leafRows first
  obtain ⟨final, rows, obs, parent, entry, out, past, earlier, body, after, key, heads,
    atParent, toEntry, inChild, whole, overlapPay, maskPay, profilePay,
    decoded, replay, decoderRun, replayLookup⟩ :=
    trailing_original_capped_after_first_finite_relative_decoder M coins T K q D β den
      words global errorCap initial hQ hD zero queryWidth covered v j blank hit mode
  have gross : trailingObservedGrossAccurateChild q words global errorCap rows v j := by
    obtain ⟨_, actualRows, actualRun, accurate⟩ :=
      trailing_original_capped_noncrossing_implies_gross M coins T K q D β den
        words global errorCap initial v j hit
    have sameRows : actualRows = rows := congrArg Prod.snd (Option.some.inj (actualRun.symm.trans obs))
    exact sameRows ▸ accurate
  have widthEq : width = leafRows * (4 * q) := rfl
  have loEq : lo = N + first * (4 * q) := by
    change N + v.2.val * (b * width) + j.val * width =
      N + (v.2.val * (b * leafRows) + j.val * leafRows) * (4 * q)
    rw [widthEq, Nat.add_mul]
    simp only [Nat.mul_assoc, Nat.add_assoc]
  have divisibility : 64 ∣ width := by
    rw [widthEq]
    exact Nat.dvd_mul_left_of_dvd leafDiv leafRows
  have scale : 4 * (width / 64) = width / 16 := by
    have noRemainder := Nat.mod_eq_zero_of_dvd divisibility
    have division := Nat.div_add_mod' width 64
    omega
  let query := sourceLeafCommand global N (4 * q)
  let tuples := beforeQueryActualWholeTuples lo q (width / 64) rows
  have selectedReply (k : Fin (width / 64)) :
      trailingAbsoluteReplyAt replay (lo + selectedStage q (width / 64) k) = some (tuples k) := by
    let a := lo + selectedStage q (width / 64) k
    have aIn : lo ≤ a ∧ a < lo + width := by
      have slot : selectedStage q (width / 64) k < 4 * (width / 64) :=
        selectedStage_in_window q (width / 64) k
      have le : width / 16 ≤ width := Nat.div_le_self _ _
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (by omega) _⟩
    have rootLe : root ≤ lo := Nat.le_add_right _ _
    obtain ⟨reply, childReply, wholeReply⟩ :=
      trailing_original_child_whole_reply_is_body_reply M source coins root lo (lo + width) K a
        rootLe aIn atParent toEntry inChild whole
    have got : tuples k = reply := by
      change (trailingAbsoluteReplyAt rows a).getD (fun _ => false) = reply
      rw [wholeReply, Option.getD_some]
    change trailingAbsoluteReplyAt replay a = some (tuples k)
    rw [got]
    exact (replayLookup a).trans childReply
  have selectedPop (i : Fin κ) (k : Fin (width / 64)) :
      query (lo + selectedStage q (width / 64) k) i = .pop := by
    rw [loEq]
    exact trailing_original_selected_leaf_slot_is_pop global N q first (width / 64)
      hQ populationLower k i
  refine ⟨final, rows, obs, parent, entry, out, past, earlier, body, after, key, heads,
    atParent, toEntry, inChild, whole, overlapPay, maskPay, profilePay,
    decoded, replay, decoderRun, replayLookup, gross, ?_⟩
  intro i
  have actualReplies (k : Fin (width / 64)) : trailingAbsoluteReplyAt replay
      (N + first * (4 * q) + selectedStage q (width / 64) k) = some (tuples k) := by
    rw [← loEq]
    exact selectedReply k
  have actualOrder (a b : Fin (width / 64)) (h : a.val < b.val) :
      sourcePopRank query i (N + first * (4 * q)) (selectedStage q (width / 64) a) <
        sourcePopRank query i (N + first * (4 * q)) (selectedStage q (width / 64) b) := by
    rw [← loEq]
    exact trailing_original_source_pop_rank_strict_after_pop query i lo
      (selectedStage q (width / 64) a) (selectedStage q (width / 64) b)
      (trailing_original_selected_stage_strictly_ordered q (width / 64) a b h) (selectedPop i a)
  obtain ⟨guess, isGuess, exactPayload⟩ :=
    trailing_original_late_relative_guess_uses_actual_replies width q N first leafRows
      hQ widthEq scale global replay i tuples actualReplies actualOrder
  rw [← loEq] at isGuess exactPayload
  exact ⟨guess, isGuess, exactPayload⟩

end TwoTapes.TrailingInput
