module

public import TrailingOriginalSelectedWholeError
public import TrailingOriginalSelectedRowArithmetic

@[expose] public section

/-! Original measured censored-accuracy row with stock selected source and index arithmetic. -/

namespace TwoTapes.ReplyCutResource

abbrev Parent (b H : Nat) := Σ d : Fin H, Fin (b ^ d.val)

def childWidth (b H n₀ : Nat) (d : Fin H) : Nat :=
  b ^ (H - (d.val + 1)) * n₀

def parentStart (b H n₀ q : Nat) (v : Parent b H) : Nat :=
  q + v.2.val * (b * childWidth b H n₀ v.1)

end TwoTapes.ReplyCutResource

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder
open TwoTapes.ReplyCutResource


/-- Whole selected reply errors from the same actual completed row
trace, before removing the one consultation-crossing interval. -/
def trailingObservedGrossAccurateChild {p κ N b H : Nat}
    (q : Nat) (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat)
    (errorCap : Fin H → Nat)
    (rows : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool)))
    (v : Parent b H) (j : Fin b) : Prop :=
  let leaf := 4 * q
  let m := childWidth b H leaf v.1
  let lo := parentStart b H leaf N v + j.val * m
  let query := sourceLeafCommand global N leaf
  tupleErrorCount (beforeQueryActualWholeTuples lo q (m / 64) rows)
    (sourceTrueSelectedTuple q (m / 64) query N lo (fun i => List.ofFn (words i))) ≤ errorCap v.1

/-- Gross accuracy is an event of the actual finite observation.
A missing full completion has no gross accuracy, not a guessed tuple. -/
def trailingActualCappedGrossAccurate {p κ N b H : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K q : Nat) (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat)
    (errorCap : Fin H → Nat) (initial : ReplayState p Q Sym) (v : Parent b H) (j : Fin b) : Prop :=
  let source := paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q))
  ∃ (last : TrailingState p Q Sym (StoreTuple κ))
      (rows : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))),
    runTrailingToReply M source coins T K (trailingInitial initial) = some (last,rows) ∧
      trailingObservedGrossAccurateChild q words global errorCap rows v j

private theorem actual_selected_sample_size_reciprocal {samples ν : Nat}
    (G E : Nat) (hG : 2 ≤ G) (hE : 0 < E) (hν : ν = 2 * (E * G ^ 2))
    (wrong : Fin ν → Fin samples → Prop) (missing : Fin samples → Prop)
    (marginal : ∀ i, (2 * G) * indexEventCount (wrong i) ≤ (G - 2) * samples)
    (lost : (2 * (G - 1)) * indexEventCount missing ≤ samples) :
    samples ≤ (2 * (G - 1)) * indexEventCount (fun d =>
      indexedSelectedErrorCount wrong d ≤ E * G ^ 2 - E * G ∧ ¬ missing d) := by
  subst ν
  exact indexed_reciprocal_selected_accuracy_survives_timeouts G E hG hE wrong missing marginal lost

/-- On the full original index of finite coin tables, a bound on each
actual designated wrong-probe marginal and a bound on this fixed input's
actual capped mean imply the gross accuracy row used in the crossing
debit. Missing whole runs are charged K and are never counted accurate.
This finite step does not assume independent reply errors. -/
theorem actual_trailing_fixed_input_censored_accuracy_row
    {p κ N b H samples : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (tables : Fin samples → CoinTable)
    (T K q G E mean : Nat) (hG : 2 ≤ G) (hE : 0 < E)
    (hK : 0 < K) (threshold : (2 * (G - 1)) * mean ≤ K)
    (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat) (errorCap : Fin H → Nat)
    (initial : ReplayState p Q Sym) (startsAtZero : initial.header.ordinal = 0)
    (v : Parent b H) (j : Fin b)
    (sampleSize : childWidth b H (4 * q) v.1 / 64 = 2 * (E * G ^ 2))
    (capExact : errorCap v.1 = E * G ^ 2 - E * G)
    (covered : parentStart b H (4 * q) N v + j.val * childWidth b H (4 * q) v.1 +
      childWidth b H (4 * q) v.1 ≤ T)
    (marginal :
      let m := childWidth b H (4 * q) v.1
      let lo := parentStart b H (4 * q) N v + j.val * m
      let query := sourceLeafCommand global N (4 * q)
      let source := paperBinaryStoreCommands N T words query
      let truth := sourceTrueSelectedTuple q (m / 64) query N lo (fun i => List.ofFn (words i))
      ∀ i : Fin (m / 64), (2 * G) * indexEventCount (fun d : Fin samples =>
        trailingDesignatedProbeWrong M source (tables d) (trailingSelectedAbsoluteOrdinal lo q (m / 64) i)
          K (trailingInitial initial) (truth i)) ≤ (G - 2) * samples)
    (meanUpper :
      let source := paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q))
      sumFin (fun d => trailingCappedMeasuredCost M source (tables d) T K (trailingInitial initial)) ≤
        mean * samples) :
    samples ≤ (2 * (G - 1)) * indexEventCount (fun d : Fin samples =>
      trailingActualCappedGrossAccurate M (tables d) T K q words global errorCap initial v j) := by
  let m := childWidth b H (4 * q) v.1
  let lo := parentStart b H (4 * q) N v + j.val * m
  let ν := m / 64
  let cap := E * G ^ 2 - E * G
  let factor := 2 * (G - 1)
  let query := sourceLeafCommand global N (4 * q)
  let source := paperBinaryStoreCommands N T words query
  let truth := sourceTrueSelectedTuple q ν query N lo (fun i => List.ofFn (words i))
  let observed (d : Fin samples) := runTrailingToReply M source (tables d) T K (trailingInitial initial)
  let missing (d : Fin samples) := observed d = none
  let charge (d : Fin samples) := trailingCappedMeasuredCost M source (tables d) T K (trailingInitial initial)
  let wrong (i : Fin ν) (d : Fin samples) :=
    trailingDesignatedProbeWrong M source (tables d) (trailingSelectedAbsoluteOrdinal lo q ν i) K
      (trailingInitial initial) (truth i)
  have timeoutAtCap (d : Fin samples) (miss : missing d) : K ≤ charge d := by
    change observed d = none at miss
    change runTrailingToReply M source (tables d) T K (trailingInitial initial) = none at miss
    simp only [charge,trailingCappedMeasuredCost,miss,Nat.le_refl]
  have timeoutBound : K * indexEventCount missing ≤ sumFin charge :=
    indexed_timeout_markov_from_charge K charge missing timeoutAtCap
  have underCap : K * (factor * indexEventCount missing) ≤ K * samples := by
    calc
      _ = factor * (K * indexEventCount missing) := by ac_rfl
      _ ≤ factor * sumFin charge := Nat.mul_le_mul_left _ timeoutBound
      _ ≤ factor * (mean * samples) := Nat.mul_le_mul_left _ meanUpper
      _ = (factor * mean) * samples := (Nat.mul_assoc _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ threshold
  have timeoutMass : factor * indexEventCount missing ≤ samples := Nat.le_of_mul_le_mul_left underCap hK
  let good (d : Fin samples) := indexedSelectedErrorCount wrong d ≤ cap ∧ ¬ missing d
  have goodMass : samples ≤ factor * indexEventCount good :=
    actual_selected_sample_size_reciprocal G E hG hE sampleSize wrong missing marginal timeoutMass
  have short : 4 * ν ≤ m := by
    calc
      _ ≤ 64 * ν := Nat.mul_le_mul_right _ (by decide)
      _ ≤ m := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have span : lo + 4 * ν ≤ T := Nat.le_trans (Nat.add_le_add_left short lo) covered
  have wordsAgree (d : Fin samples) (seen : good d) :
      trailingActualCappedGrossAccurate M (tables d) T K q words global errorCap initial v j := by
    cases trace : observed d with
    | none => exact False.elim (seen.2 trace)
    | some out =>
      rcases out with ⟨last,rows⟩
      have exactCount : tupleErrorCount (beforeQueryActualWholeTuples lo q ν rows) truth =
          indexedSelectedErrorCount wrong d :=
        trailing_actual_selected_tuple_error_count_is_probe_sum M (tables d) T K q ν lo span
          words global initial startsAtZero trace
      have correct : tupleErrorCount (beforeQueryActualWholeTuples lo q ν rows) truth ≤ errorCap v.1 := by
        rw [exactCount,capExact]
        exact seen.1
      exact ⟨last,rows,trace,correct⟩
  exact Nat.le_trans goodMass (Nat.mul_le_mul_left _ (indexed_event_count_mono wordsAgree))

theorem trailing_selected_absolute_inside_covered_child
    (lo m q T : Nat) (covered : lo + m ≤ T) :
    ∀ i : Fin (m / 64), trailingSelectedAbsoluteOrdinal lo q (m / 64) i < T := by
  intro i
  change lo + selectedStage q (m / 64) i < T
  have fits : 4 * (m / 64) ≤ m := by
    calc
      _ ≤ 64 * (m / 64) := Nat.mul_le_mul_right _ (by decide : 4 ≤ 64)
      _ = (m / 64) * 64 := Nat.mul_comm _ _
      _ ≤ m := Nat.div_mul_le_self m 64
  exact Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (selectedStage_in_window q (m / 64) i) lo)
    (Nat.le_trans (Nat.add_le_add_left fits lo) covered)

end TwoTapes.TrailingInput
