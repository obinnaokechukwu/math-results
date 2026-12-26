module

public import AdaptiveInitActualOutcomeListLaw
public import AdaptiveInitAdditiveOutcomeScore

@[expose] public section

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder TwoTapes.AdaptiveCube

def originalOutcomeCost {p : Nat} {Q Cmd Sym Reply : Type} (fuel : Nat) :
    AttemptOutcome p Q Cmd Sym Reply → Nat
  | none => fuel
  | some (_, rows) => rows.length

def originalOutcomeTimeout {p : Nat} {Q Cmd Sym Reply : Type} :
    AttemptOutcome p Q Cmd Sym Reply → Bool
  | none => true
  | some _ => false

/-- Bounded whole original reply mismatch on a completed observation.
An absent reply, including a timeout, is not counted as an incorrect reply. -/
def originalCompletedWrong {p : Nat} {Q Cmd Sym Reply : Type} [DecidableEq Reply]
    (ordinal : Nat) (correct : Reply) : AttemptOutcome p Q Cmd Sym Reply → Bool
  | none => false
  | some (_, rows) => rows.any fun row =>
      decide (row.ordinalBefore = ordinal) &&
        match row.reply with
        | none => false
        | some got => decide (got ≠ correct)

theorem route_timeout_charged_not_wrong {p : Nat} {Q Cmd Sym Reply : Type} [DecidableEq Reply]
    (fuel ordinal : Nat) (correct : Reply) :
    originalOutcomeCost fuel (none : AttemptOutcome p Q Cmd Sym Reply) = fuel ∧
      originalOutcomeTimeout (none : AttemptOutcome p Q Cmd Sym Reply) = true ∧
      (originalCompletedWrong ordinal correct (none : AttemptOutcome p Q Cmd Sym Reply)) = false :=
  ⟨rfl, rfl, rfl⟩

theorem original_timeout_count_paid_by_cost {W : Type} {p : Nat} {Q Cmd Sym Reply : Type}
    (eval : W → AttemptOutcome p Q Cmd Sym Reply) (ws : List W) (K : Nat) :
    K * countOn (fun w => originalOutcomeTimeout (eval w)) ws ≤
      scoreTotal (fun w => originalOutcomeCost K (eval w)) ws := by
  rw [← scoreTotal_indicator (fun w => originalOutcomeTimeout (eval w)) ws,
    ← scoreTotal_mul_left]
  apply scoreTotal_mono_on
  intro w _
  cases h : eval w <;> simp [originalOutcomeTimeout, originalOutcomeCost]

theorem trailing_actual_finite_capped_cost_sum
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (cut K : Nat)
    (s : TrailingState p Q Sym Cmd) (reset : s.work.header.nextCoin = 0) :
    scoreTotal (fun w => originalOutcomeCost K
      (runTrailingSerialToReply M source (readAt w) cut K 0 s)) (words K) * 2^(cut*K) =
    scoreTotal (fun w => originalOutcomeCost K
      (runTrailingToReply M source (fun i j => readAt w (j*cut+i)) cut K s))
        (words (cut*K)) * 2^K := by
  have budget : s.work.header.nextCoin + K ≤ K := by simp [reset]
  let left := fun w => runTrailingSerialToReply M source (readAt w) cut K 0 s
  let right := fun w => runTrailingToReply M source (fun i j => readAt w (j*cut+i)) cut K s
  exact normalized_finite_additive_outcome_score left right (words K) (words (cut*K))
    (2^K) (2^(cut*K)) (originalOutcomeCost K)
    (trailing_actual_original_list_outcome_count M source cut K K s budget)

theorem trailing_actual_completed_whole_wrong_count
    {p : Nat} {Q Cmd Sym Reply : Type} [DecidableEq Reply]
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (cut K : Nat)
    (s : TrailingState p Q Sym Cmd) (reset : s.work.header.nextCoin = 0)
    (ordinal : Nat) (correct : Reply) :
    countOn (fun w => originalCompletedWrong ordinal correct
      (runTrailingSerialToReply M source (readAt w) cut K 0 s)) (words K) * 2^(cut*K) =
    countOn (fun w => originalCompletedWrong ordinal correct
      (runTrailingToReply M source (fun i j => readAt w (j*cut+i)) cut K s))
        (words (cut*K)) * 2^K := by
  exact trailing_actual_original_list_outcome_count M source cut K K s
    (by simp [reset]) (originalCompletedWrong ordinal correct)

end TwoTapes.TrailingInput
