module

public import TrailingOriginalGrossRowsFromSelectedTranscript
public import AdaptiveInitActualOutcomeListLaw

@[expose] public section

/-! One simultaneous selected-transcript predicate on the actual
completed optional output, using the genuine original joint census. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.AdaptiveCube

noncomputable def trailingOriginalSelectedOutcomeBit {p κ N b H : Nat} {Q Sym : Type}
    (q : Nat) (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat) :
    Option (TrailingState p Q Sym (StoreTuple κ) ×
       List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))) → Bool := by
  classical
  exact fun value => match value with
  | none => false
  | some (_,rows) => decide (∀ (v : Parent b H) (j : Fin b),
      let m := childWidth b H (4 * q) v.1
      let lo := parentStart b H (4 * q) N v + j.val * m
      let truth := sourceTrueSelectedTuple q (m / 64) (sourceLeafCommand global N (4*q))
        N lo (fun i => List.ofFn (words i))
      ∀ k : Fin (m / 64), trailingAbsoluteReplyAt rows (trailingSelectedAbsoluteOrdinal lo q (m / 64) k) =
        some (truth k))

/-- The single joint accepted-output event has the exact same
normalized census in genuine chronological bits and original
column-major ambient coin tables. -/
theorem trailing_original_serial_transcript_rectangle_density
    {p κ N b H : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool))
    (T K q factor : Nat) (data : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat)
    (initial : ReplayState p Q Sym)
    (reset : (trailingInitial (Cmd := StoreTuple κ) initial).work.header.nextCoin = 0)
    (paid :
      let source := paperBinaryStoreCommands N T data (sourceLeafCommand global N (4*q))
      let accept := trailingOriginalSelectedOutcomeBit (p := p) (b := b) (H := H) (Q := Q) (Sym := Sym) q data global
      2^K ≤ factor * countOn (fun w => accept
        (runTrailingSerialToReply M source (readAt w) T K 0 (trailingInitial initial))) (words K)) :
    let source := paperBinaryStoreCommands N T data (sourceLeafCommand global N (4*q))
    let accept := trailingOriginalSelectedOutcomeBit (p := p) (b := b) (H := H) (Q := Q) (Sym := Sym) q data global
    2^(T*K) ≤ factor * countOn (fun w => accept
      (runTrailingToReply M source (fun i j => readAt w (j*T+i)) T K (trailingInitial initial)))
      (words (T*K)) := by
  intro source accept
  let serial := countOn (fun w => accept
    (runTrailingSerialToReply M source (readAt w) T K 0 (trailingInitial initial))) (words K)
  let rectangle := countOn (fun w => accept
    (runTrailingToReply M source (fun i j => readAt w (j*T+i)) T K (trailingInitial initial))) (words (T*K))
  have budget : (trailingInitial (Cmd := StoreTuple κ) initial).work.header.nextCoin + K ≤ K := by
    rw [reset, Nat.zero_add]
    exact Nat.le_refl K
  have identity : serial * 2^(T*K) = rectangle * 2^K :=
    trailing_actual_original_list_outcome_count M source T K K (trailingInitial initial)
      budget accept
  have own : 2^K ≤ factor * serial := paid
  have scaled : 2^(T*K) * 2^K ≤ (factor * rectangle) * 2^K := calc
    _ = 2^K * 2^(T*K) := Nat.mul_comm _ _
    _ ≤ (factor * serial) * 2^(T*K) := Nat.mul_le_mul_right _ own
    _ = factor * (serial * 2^(T*K)) := Nat.mul_assoc _ _ _
    _ = factor * (rectangle * 2^K) := congrArg (fun x => factor*x) identity
    _ = _ := (Nat.mul_assoc _ _ _).symm
  exact (Nat.mul_le_mul_right_iff (Nat.two_pow_pos K)).mp scaled

/-- A joint accepting *whole* rectangular output implies the exact
selected-probe certificate at the same cap, on the same original table. -/
theorem trailing_original_rectangular_outcome_transcript_certificate
    {p κ N b H : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K q : Nat) (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat)
    (initial : ReplayState p Q Sym) (startsAtZero : initial.header.ordinal = 0)
    (queryWidth : b ^ H * (4*q) = N) (covered : N+N ≤ T)
    (hit : let source := paperBinaryStoreCommands N T words (sourceLeafCommand global N (4*q))
      trailingOriginalSelectedOutcomeBit (b := b) (H := H) q words global
        (runTrailingToReply M source coins T K (trailingInitial initial)) = true) :
    trailingOriginalSelectedTranscriptAtCap (b := b) (H := H) M coins T K q words global initial := by
  classical
  let leaf := 4*q
  let query := sourceLeafCommand global N leaf
  let source := paperBinaryStoreCommands N T words query
  change trailingOriginalSelectedOutcomeBit (b := b) (H := H) q words global
    (runTrailingToReply M source coins T K (trailingInitial initial)) = true at hit
  cases observed : runTrailingToReply M source coins T K (trailingInitial initial) with
  | none =>
      rw [observed] at hit
      change false = true at hit
      cases hit
  | some outcome =>
      obtain ⟨last,rows⟩ := outcome
      rw [observed] at hit
      have actual : ∀ (v : Parent b H) (j : Fin b),
          let m := childWidth b H leaf v.1
          let lo := parentStart b H leaf N v + j.val * m
          let truth := sourceTrueSelectedTuple q (m / 64) query N lo
            (fun i => List.ofFn (words i))
          ∀ k : Fin (m / 64), trailingAbsoluteReplyAt rows (trailingSelectedAbsoluteOrdinal lo q (m / 64) k) =
            some (truth k) := of_decide_eq_true hit
      refine ⟨last,rows,observed,fun v j k => ?_⟩
      let m := childWidth b H leaf v.1
      let lo := parentStart b H leaf N v + j.val * m
      let d := trailingSelectedAbsoluteOrdinal lo q (m / 64) k
      have shifted : lo + m = N + (parentStart b H leaf 0 v + j.val * m + m) := by
        unfold lo parentStart
        rw [Nat.zero_add]
        ac_rfl
      have childFit : lo + m ≤ T := by
        calc
          _ = N + (parentStart b H leaf 0 v + j.val * m + m) := shifted
          _ ≤ N + (b ^ H * leaf) :=
            Nat.add_le_add_left (actual_rate_child_end_fits_query leaf v j) N
          _ = N + N := congrArg (fun x : Nat => N+x) queryWidth
          _ ≤ T := covered
      have inside : d < T := trailing_selected_absolute_inside_covered_child lo m q T childFit k
      have began : (trailingInitial (Cmd := StoreTuple κ) initial).work.header.ordinal ≤ d := by
        change initial.header.ordinal ≤ d
        rw [startsAtZero]
        exact Nat.zero_le _
      obtain ⟨reply,probe,whole⟩ :=
        trailing_original_whole_probe_same_designated_reply M source coins d T K ⟨began,inside⟩ observed
      have truth := actual v j k
      have same := Option.some.inj (whole.symm.trans truth)
      exact probe.trans (congrArg some same)

end TwoTapes.TrailingInput
