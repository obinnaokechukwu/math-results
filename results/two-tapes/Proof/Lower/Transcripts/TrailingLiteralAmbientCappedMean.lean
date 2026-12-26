module

public import TrailingLiteralAmbientProbeIndex
public import AdaptiveInitSameInputMeanUpper
public import TrailingOriginalAmbientIndexCore

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.AdaptiveCube TwoTapes.ReplyCutResource

/-- On the literal Fin enumeration, the actual full-cut measured
capped work is precisely the original score over the same word list. -/
theorem trailing_literal_ambient_measured_capped_sum_eq_score_total
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (T K : Nat) (s : TrailingState p Q Sym Cmd) (ws : List (List Bool)) :
    sumFin (fun d : Fin ws.length =>
      trailingCappedMeasuredCost M source (trailingLiteralAmbientCoinTable T ws d) T K s) =
    scoreTotal (fun w =>
      originalOutcomeCost K
        (runTrailingToReply M source (fun i j => readAt w (j * T + i)) T K s)) ws := by
  let score : List Bool → Nat := fun w =>
    trailingCappedMeasuredCost M source (fun i j => readAt w (j * T + i)) T K s
  have sameScore : score = fun w =>
      originalOutcomeCost K
        (runTrailingToReply M source (fun i j => readAt w (j * T + i)) T K s) := by
    funext w
    change
      (match runTrailingToReply M source (fun i j => readAt w (j * T + i)) T K s with
       | none => K
       | some (_, rows) => rows.length) =
      originalOutcomeCost K
        (runTrailingToReply M source (fun i j => readAt w (j * T + i)) T K s)
    cases runTrailingToReply M source (fun i j => readAt w (j * T + i)) T K s with
    | none => rfl
    | some result => cases result <;> rfl
  calc
    sumFin (fun d : Fin ws.length =>
      trailingCappedMeasuredCost M source (trailingLiteralAmbientCoinTable T ws d) T K s) =
        (ws.map score).sum := trailing_literal_finite_list_score_sum ws score
    _ = scoreTotal (fun w => originalOutcomeCost K
          (runTrailingToReply M source (fun i j => readAt w (j * T + i)) T K s)) ws :=
      congrArg (fun f : List Bool → Nat => (ws.map f).sum) sameScore

/-- A true serial billed-cap bound pays the actual mean premise of the
censored finite row on that same complete literal rectangular population. -/
theorem trailing_literal_ambient_measured_capped_mean_upper
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (T K mean : Nat) (s : TrailingState p Q Sym Cmd)
    (reset : s.work.header.nextCoin = 0)
    (serialUpper : scoreTotal (fun w =>
      originalOutcomeCost K
        (runTrailingSerialToReply M source (readAt w) T K 0 s)) (words K) ≤ mean * 2 ^ K) :
    sumFin (fun d : Fin (words (T * K)).length =>
      trailingCappedMeasuredCost M source (trailingLiteralAmbientCoinTable T (words (T * K)) d)
        T K s) ≤ mean * (words (T * K)).length := by
  have wordLength (n : Nat) : (words n).length = 2 ^ n := by
    induction n with
    | zero => rfl
    | succ n ih =>
        simp only [words, List.length_append, List.length_map, ih, Nat.pow_succ, Nat.mul_two]
  rw [trailing_literal_ambient_measured_capped_sum_eq_score_total M source T K s (words (T * K))]
  rw [wordLength]
  exact trailing_same_input_capped_mean_upper_to_table M source T K mean s reset serialUpper

end TwoTapes.TrailingInput
