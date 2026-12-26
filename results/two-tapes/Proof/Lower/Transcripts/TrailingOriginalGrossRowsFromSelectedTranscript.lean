module

public import TrailingOriginalGrossAccuracyRow
public import StagedRateParentChronology

@[expose] public section

/-! Exact joint selected-reply certificate on the one completed
original store trace. It pays the actual gross accuracy row without
any bound on an individual marginal or on the mean cost. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource

def trailingOriginalSelectedTranscriptAtCap {p κ N b H : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K q : Nat) (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat)
    (initial : ReplayState p Q Sym) : Prop :=
  let leaf := 4 * q
  let query := sourceLeafCommand global N leaf
  let source := paperBinaryStoreCommands N T words query
  ∃ (last : TrailingState p Q Sym (StoreTuple κ))
      (rows : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))),
    runTrailingToReply M source coins T K (trailingInitial initial) = some (last,rows) ∧
      ∀ (v : Parent b H) (j : Fin b),
        let m := childWidth b H leaf v.1
        let lo := parentStart b H leaf N v + j.val * m
        let truth := sourceTrueSelectedTuple q (m / 64) query N lo
          (fun i => List.ofFn (words i))
        ∀ i : Fin (m / 64),
          trailingDesignatedObservedReply M source coins (trailingSelectedAbsoluteOrdinal lo q (m / 64) i)
            K (trailingInitial initial) = some (truth i)

/-- A genuine completed original trace with the simultaneously
correct selected tuples has gross accuracy on every actual child.
The original cutoff, tape words, scheduled source and coins all stay fixed. -/
theorem trailing_original_selected_transcript_implies_capped_gross
    {p κ N b H : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K q : Nat) (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat)
    (errorCap : Fin H → Nat) (initial : ReplayState p Q Sym)
    (startsAtZero : initial.header.ordinal = 0)
    (queryWidth : b ^ H * (4 * q) = N) (covered : N + N ≤ T)
    (cert : trailingOriginalSelectedTranscriptAtCap (b := b) (H := H)
      M coins T K q words global initial)
    (v : Parent b H) (j : Fin b) :
    trailingActualCappedGrossAccurate M coins T K q words global errorCap initial v j := by
  classical
  obtain ⟨last,rows,observed,good⟩ := cert
  let leaf := 4 * q
  let m := childWidth b H leaf v.1
  let lo := parentStart b H leaf N v + j.val * m
  let ν := m / 64
  let query := sourceLeafCommand global N leaf
  let source := paperBinaryStoreCommands N T words query
  let truth := sourceTrueSelectedTuple q ν query N lo (fun i => List.ofFn (words i))
  have shifted : lo + m = N + (parentStart b H leaf 0 v + j.val * m + m) := by
    unfold lo parentStart
    rw [Nat.zero_add]
    ac_rfl
  have childFit : lo + m ≤ T := by
    calc
      _ = N + (parentStart b H leaf 0 v + j.val * m + m) := shifted
      _ ≤ N + (b ^ H * leaf) :=
        Nat.add_le_add_left (actual_rate_child_end_fits_query leaf v j) N
      _ = N + N := congrArg (fun width : Nat => N + width) queryWidth
      _ ≤ T := covered
  have short : 4 * ν ≤ m := by
    calc
      _ ≤ 64 * ν := Nat.mul_le_mul_right _ (by decide)
      _ ≤ m := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have span : lo + 4 * ν ≤ T := Nat.le_trans (Nat.add_le_add_left short lo) childFit
  let wrong (i : Fin ν) := trailingDesignatedProbeWrong M source coins
    (trailingSelectedAbsoluteOrdinal lo q ν i) K (trailingInitial initial) (truth i)
  have literal (i : Fin ν) : trailingDesignatedObservedReply M source coins
      (trailingSelectedAbsoluteOrdinal lo q ν i) K (trailingInitial initial) = some (truth i) :=
    good v j i
  have absent (i : Fin ν) : ¬ wrong i := by
    rintro ⟨answer,reply,neq⟩
    have same : truth i = answer := Option.some.inj ((literal i).symm.trans reply)
    exact neq same.symm
  have exactCount : tupleErrorCount (beforeQueryActualWholeTuples lo q ν rows) truth =
      sumFin (fun i : Fin ν => @ite Nat (wrong i) (Classical.propDecidable _) 1 0) :=
    trailing_actual_selected_tuple_error_count_is_probe_sum M coins T K q ν lo span
      words global initial startsAtZero observed
  have indicators : (fun i : Fin ν => @ite Nat (wrong i) (Classical.propDecidable _) 1 0) =
      fun _ => 0 :=
    funext fun i => ite_eq_right (absent i)
  have zeroErrors : tupleErrorCount (beforeQueryActualWholeTuples lo q ν rows) truth = 0 := by
    rw [exactCount, indicators, sumFin_const, Nat.mul_zero]
  refine ⟨last,rows,observed,?_⟩
  change tupleErrorCount (beforeQueryActualWholeTuples lo q ν rows) truth ≤ errorCap v.1
  rw [zeroErrors]
  exact Nat.zero_le _

/-- The exact existing crossed-product gross row is paid by the
joint transcript event on a genuine finite population of coin tables;
the scale cap is unchanged and no per-report marginal enters. -/
theorem trailing_original_gross_rows_from_selected_transcript_mass
    {p κ N b H samples : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool))
    (tables : Fin samples → CoinTable)
    (T K q factor : Nat) (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat)
    (errorCap : Fin H → Nat) (initial : ReplayState p Q Sym)
    (startsAtZero : initial.header.ordinal = 0)
    (queryWidth : b ^ H * (4 * q) = N) (covered : N + N ≤ T)
    (mass : samples ≤ factor * indexEventCount (fun d =>
      trailingOriginalSelectedTranscriptAtCap (b := b) (H := H)
        M (tables d) T K q words global initial))
    (v : Parent b H) (j : Fin b) :
    samples ≤ factor * indexEventCount (fun d =>
      trailingActualCappedGrossAccurate M (tables d) T K q words global errorCap initial v j) := by
  refine Nat.le_trans mass (Nat.mul_le_mul_left factor (indexed_event_count_mono ?_))
  exact fun d hit => trailing_original_selected_transcript_implies_capped_gross M (tables d)
    T K q words global errorCap initial startsAtZero queryWidth covered hit v j

end TwoTapes.TrailingInput
