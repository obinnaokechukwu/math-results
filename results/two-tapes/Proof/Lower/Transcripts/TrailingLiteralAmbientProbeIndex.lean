module

public import TrailingOriginalAmbientIndexCore
public import TrailingOriginalEarlyWrongBitCore
public import AdaptiveInitCubeMaskSemantics
public import AdaptiveInitFiniteOutcomeListLaw

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.AdaptiveCube TwoTapes.ReplyCutResource

/-- Index an actual literal list of rectangular coin words, preserving
every occurrence and the original column-major coin reader. -/
def trailingLiteralAmbientCoinTable (T : Nat) (ws : List (List Bool))
    (choice : Fin ws.length) : CoinTable :=
  fun i j => readAt (ws.get choice) (j * T + i)

/-- The indexed sum reads exactly one score for each occurrence in the
literal finite population. No reordering or uniqueness is assumed. -/
theorem trailing_literal_finite_list_score_sum
    {X : Type} (ws : List X) (score : X → Nat) :
    sumFin (fun i : Fin ws.length => score (ws.get i)) = (ws.map score).sum := by
  unfold sumFin
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      rw [List.ofFn_succ, List.map_cons]
      simp only [List.sum_cons]
      exact congrArg (fun total : Nat => score w + total) ih

/-- On the literal indexed population, the actual decoder input's
wrong-probe count is the original wrong-mask count on that very list. -/
theorem trailing_literal_ambient_designated_probe_wrong_count
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (T d K : Nat) (s : TrailingState p Q Sym Cmd) (truth : Reply)
    (ws : List (List Bool)) :
    indexEventCount (fun i : Fin ws.length =>
      trailingDesignatedProbeWrong M source (trailingLiteralAmbientCoinTable T ws i)
        d K s truth) =
    countOn (fun w => originalEarlyWrongBit d truth
      (runTrailingToReply M source (fun i j => readAt w (j * T + i)) (d + 1) K s)) ws := by
  let probe (i : Fin ws.length) : Prop :=
    trailingDesignatedProbeWrong M source (trailingLiteralAmbientCoinTable T ws i) d K s truth
  let pick : List Bool → Bool := fun w => originalEarlyWrongBit d truth
    (runTrailingToReply M source (fun i j => readAt w (j * T + i)) (d + 1) K s)
  let score : List Bool → Nat := fun w => if pick w = true then 1 else 0
  change indexEventCount probe = countOn pick ws
  have same (i : Fin ws.length) : probe i ↔ pick (ws.get i) = true := by
    simp only [probe, pick, trailingDesignatedProbeWrong,
      trailingDesignatedObservedReply, originalEarlyWrongBit, decide_eq_true_eq] <;> rfl
  have indicator (i : Fin ws.length) :
      (@ite Nat (probe i) (Classical.propDecidable (probe i)) 1 0) = score (ws.get i) := by
    change (@ite Nat (probe i) (Classical.propDecidable (probe i)) 1 0) =
      (if pick (ws.get i) = true then (1 : Nat) else 0)
    by_cases accepted : probe i
    · have bit : pick (ws.get i) = true := (same i).mp accepted
      rw [ite_eq_left accepted, ite_eq_left bit]
    · have bit : ¬ pick (ws.get i) = true := fun h => accepted ((same i).mpr h)
      rw [ite_eq_right accepted, ite_eq_right bit]
  have sumIsCount (wordsList : List (List Bool)) :
      (wordsList.map score).sum = countOn pick wordsList := by
    induction wordsList with
    | nil => rfl
    | cons w ws ih =>
        rw [List.map_cons, List.sum_cons, ih]
        cases chosen : pick w <;> simp [score, countOn, chosen, Nat.add_comm]
  calc
    indexEventCount probe = sumFin (fun i : Fin ws.length => score (ws.get i)) := by
      unfold indexEventCount
      exact congrArg (fun f : Fin ws.length → Nat => sumFin f) (funext indicator)
    _ = (ws.map score).sum := trailing_literal_finite_list_score_sum ws score
    _ = countOn pick ws := sumIsCount ws

end TwoTapes.TrailingInput
