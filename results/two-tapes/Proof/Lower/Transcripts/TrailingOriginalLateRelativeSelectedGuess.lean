module

public import DecoderWindowCore
public import TrailingOriginalLogicalPopRanks
public import TrailingOriginalLateSeparateOutputProfile
public import TrailingObservedAbsoluteReply

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.DecoderWindowCore

/-- Convert a finite relative replay to the actual selected data-offset
guess. The reply selector uses its true absolute output ordinals;
the offsets use the separate locally decoded output command profile.
Unobserved replies, out-of-range offsets, and duplicate offsets are
rejected, not padded with convenient invented bits. -/
def trailingOriginalLateRelativeSelectedGuess {p κ : Nat}
    (m q lo leafRows : Nat) (profile : Fin leafRows → Fin κ → Nat)
    (replay : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool)))
    (i : Fin κ) : Option (Guess (m / 16) (m / 64)) :=
  let ν := m / 64
  let localCuts : Fin ν → Nat := fun k => selectedStage q ν k
  let ranks := fun k => sourcePopRank (trailingOriginalLateOutputCommand (4 * q) leafRows profile)
    i 0 (localCuts k)
  let replies := fun k => trailingAbsoluteReplyAt replay (lo + localCuts k)
  let valid : Fin ν → Prop := fun k => ranks k < m / 16 ∧ (replies k).isSome = true
  letI : Decidable (∀ k, valid k) := decideFinForall ν valid (fun _ => inferInstance)
  if wellFormed : ∀ k, valid k then
    checkPayload (fun k => (⟨ranks k, (wellFormed k).1⟩, ((replies k).get (wellFormed k).2) i))
  else none

private theorem original_output_prefix_rank_at_actual_shift {κ : Nat}
    (global : Nat → Fin κ → Nat) (base leaf first leafRows : Nat) (positive : 0 < leaf)
    (i : Fin κ) (k : Nat) (inside : k ≤ leafRows * leaf) :
    sourcePopRank (trailingOriginalLateOutputCommand leaf leafRows
      (trailingOriginalLateOutputRows first leafRows global)) i 0 k =
    sourcePopRank (sourceLeafCommand global base leaf) i (base + first * leaf) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have smaller : k < leafRows * leaf := Nat.lt_of_succ_le inside
    have command := trailing_original_late_output_profile_recovers_actual_schedule
      base leaf first leafRows k positive smaller global
    simp only [sourcePopRank, Nat.zero_add, command, ih (Nat.le_of_lt smaller)]

/-- An honest separate output profile and the real selected replies
pack exactly one accepted guess with the matching actual Pop-rank
offsets and original observed reply bits. The proof does not claim
those bits are truthful; the original whole-reply accuracy bound
pays disagreements against the true data window separately. -/
theorem trailing_original_late_relative_guess_uses_actual_replies {p κ : Nat}
    (m q base first leafRows : Nat) (qPos : 0 < q) (wholeLeaves : m = leafRows * (4 * q))
    (scale : 4 * (m / 64) = m / 16)
    (global : Nat → Fin κ → Nat)
    (replay : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool)))
    (i : Fin κ) (tuples : Fin (m / 64) → Fin κ → Bool)
    (actualReplies : ∀ k, trailingAbsoluteReplyAt replay
      (base + first * (4 * q) + selectedStage q (m / 64) k) = some (tuples k))
    (actualOrder : ∀ a b : Fin (m / 64), a.val < b.val →
      sourcePopRank (sourceLeafCommand global base (4 * q)) i (base + first * (4 * q))
        (selectedStage q (m / 64) a) <
      sourcePopRank (sourceLeafCommand global base (4 * q)) i (base + first * (4 * q))
        (selectedStage q (m / 64) b)) :
    ∃ guess : Guess (m / 16) (m / 64),
      trailingOriginalLateRelativeSelectedGuess m q (base + first * (4 * q)) leafRows
        (trailingOriginalLateOutputRows first leafRows global) replay i = some guess ∧
      ∀ k,
        (guess.offsets k).val = sourcePopRank (sourceLeafCommand global base (4 * q)) i
          (base + first * (4 * q)) (selectedStage q (m / 64) k) ∧ guess.proposed k = tuples k i := by
  let ν := m / 64
  let localCuts : Fin ν → Nat := fun k => selectedStage q ν k
  let profile := trailingOriginalLateOutputRows first leafRows global
  let ranks := fun k : Fin ν => sourcePopRank (trailingOriginalLateOutputCommand (4 * q) leafRows profile)
    i 0 (localCuts k)
  let replies := fun k : Fin ν => trailingAbsoluteReplyAt replay
    (base + first * (4 * q) + localCuts k)
  have fitsOut : m / 16 ≤ m := Nat.div_le_self _ _
  have rankEq (k : Fin ν) : ranks k =
      sourcePopRank (sourceLeafCommand global base (4 * q)) i (base + first * (4 * q)) (localCuts k) := by
    apply original_output_prefix_rank_at_actual_shift global base (4 * q) first leafRows (by omega)
    rw [← wholeLeaves]
    exact Nat.le_trans (Nat.le_of_lt (selectedStage_in_window q ν k))
      (Nat.le_trans (Nat.le_of_eq scale) fitsOut)
  have present (k : Fin ν) : replies k = some (tuples k) := actualReplies k
  have good (k : Fin ν) : ranks k < m / 16 ∧ (replies k).isSome = true := by
    constructor
    · have within := selectedStage_in_window q ν k
      have le := trailing_original_source_pop_rank_le_span
        (trailingOriginalLateOutputCommand (4 * q) leafRows profile) i 0 (localCuts k)
      change ranks k ≤ localCuts k at le
      change localCuts k < 4 * ν at within
      omega
    · exact (congrArg Option.isSome (present k)).trans Option.isSome_some
  let payload (k : Fin ν) : Fin (m / 16) × Bool :=
    (⟨ranks k, (good k).1⟩, ((replies k).get (good k).2) i)
  have distinct : Function.Injective (fun k => (payload k).1) := by
    intro a b equal
    have sameRank : ranks a = ranks b := congrArg Fin.val equal
    apply Fin.ext
    by_cases ab : a.val < b.val
    · have different := actualOrder a b ab
      change sourcePopRank (sourceLeafCommand global base (4 * q)) i (base + first * (4 * q))
        (localCuts a) < sourcePopRank (sourceLeafCommand global base (4 * q)) i
        (base + first * (4 * q)) (localCuts b) at different
      rw [← rankEq a, ← rankEq b] at different
      omega
    · by_cases ba : b.val < a.val
      · have different := actualOrder b a ba
        change sourcePopRank (sourceLeafCommand global base (4 * q)) i (base + first * (4 * q))
          (localCuts b) < sourcePopRank (sourceLeafCommand global base (4 * q)) i
          (base + first * (4 * q)) (localCuts a) at different
        rw [← rankEq b, ← rankEq a] at different
        omega
      · omega
  refine ⟨guessOfPayload payload distinct, ?_, ?_⟩
  · unfold trailingOriginalLateRelativeSelectedGuess
    rw [dite_eq_left good]
    exact check_payload_honest payload distinct
  · intro k
    refine ⟨rankEq k, ?_⟩
    change ((replies k).get (good k).2) i = tuples k i
    exact congrFun (Option.get_of_eq_some (good k).2 (present k)) i

end TwoTapes.TrailingInput
