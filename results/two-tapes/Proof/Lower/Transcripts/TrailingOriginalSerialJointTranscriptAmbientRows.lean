module

public import TrailingOriginalSelectedTranscriptOutcomeLaw
public import TrailingLiteralAmbientProbeIndex

@[expose] public section

/-! An actual finite joint count on chronological words pays the same
selected transcript mass on the original literal indexed rectangle. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.AdaptiveCube

private theorem original_joint_index_bool_count {X : Type} (ws : List X) (pick : X → Bool) :
    indexEventCount (fun i : Fin ws.length => pick (ws.get i) = true) = countOn pick ws := by
  classical
  let score (w : X) := if pick w = true then (1 : Nat) else 0
  have literal (i : Fin ws.length) :
      (@ite Nat (pick (ws.get i) = true) (Classical.propDecidable _) 1 0) =
        score (ws.get i) := by
    unfold score
    by_cases chosen : pick (ws.get i) = true
    · simp only [ite_eq_left chosen]
    · simp only [ite_eq_right chosen]
  have tally (xs : List X) : (xs.map score).sum = countOn pick xs := by
    induction xs with
    | nil => rfl
    | cons w ws ih =>
        rw [List.map_cons, List.sum_cons, ih]
        cases chosen : pick w <;> simp [score, countOn, chosen, Nat.add_comm]
  calc
    _ = sumFin (fun i : Fin ws.length => score (ws.get i)) := by
      unfold indexEventCount
      exact congrArg (fun f : Fin ws.length → Nat => sumFin f) (funext literal)
    _ = (ws.map score).sum := trailing_literal_finite_list_score_sum ws score
    _ = _ := tally ws

theorem trailing_original_joint_serial_census_pays_ambient_rows
    {p κ N b H : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool))
    (T K q factor : Nat) (data : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat)
    (initial : ReplayState p Q Sym) (zero : initial.header.ordinal = 0)
    (reset : (trailingInitial (Cmd := StoreTuple κ) initial).work.header.nextCoin = 0)
    (queryWidth : b ^ H * (4 * q) = N) (covered : N + N ≤ T)
    (paid :
      let source := paperBinaryStoreCommands N T data (sourceLeafCommand global N (4 * q))
      let accept := trailingOriginalSelectedOutcomeBit (p := p) (b := b) (H := H)
        (Q := Q) (Sym := Sym) q data global
      2^K ≤ factor * countOn (fun w => accept
        (runTrailingSerialToReply M source (readAt w) T K 0 (trailingInitial initial))) (words K)) :
    let ws := words (T * K)
    ws.length ≤ factor * indexEventCount (fun d : Fin ws.length =>
      trailingOriginalSelectedTranscriptAtCap (b := b) (H := H)
        M (trailingLiteralAmbientCoinTable T ws d) T K q data global initial) := by
  intro ws
  let source := paperBinaryStoreCommands N T data (sourceLeafCommand global N (4 * q))
  let accept := trailingOriginalSelectedOutcomeBit (p := p) (b := b) (H := H)
    (Q := Q) (Sym := Sym) q data global
  let pick (w : List Bool) := accept (runTrailingToReply M source
    (fun i j => readAt w (j * T + i)) T K (trailingInitial initial))
  have sizes (n : Nat) : (words n).length = 2 ^ n := by
    induction n with
    | zero => rfl
    | succ n ih =>
        simp only [words, List.length_append, List.length_map, ih, Nat.pow_succ, Nat.mul_two]
  have dens : 2^(T*K) ≤ factor * countOn pick ws :=
    trailing_original_serial_transcript_rectangle_density M T K q factor data global initial
      reset paid
  have included (d : Fin ws.length) : pick (ws.get d) = true →
      trailingOriginalSelectedTranscriptAtCap (b := b) (H := H) M
        (trailingLiteralAmbientCoinTable T ws d) T K q data global initial := by
    intro bit
    exact trailing_original_rectangular_outcome_transcript_certificate M
      (trailingLiteralAmbientCoinTable T ws d) T K q data global initial zero queryWidth covered bit
  have census := original_joint_index_bool_count ws pick
  calc
    ws.length = 2^(T*K) := sizes (T*K)
    _ ≤ factor * countOn pick ws := dens
    _ = factor * indexEventCount (fun d : Fin ws.length => pick (ws.get d) = true) :=
      congrArg (fun n : Nat => factor * n) census.symm
    _ ≤ _ := Nat.mul_le_mul_left factor (indexed_event_count_mono included)

end TwoTapes.TrailingInput
