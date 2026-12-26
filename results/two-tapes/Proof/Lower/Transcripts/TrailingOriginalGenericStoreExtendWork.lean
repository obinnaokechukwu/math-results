module

public import TrailingOriginalGenericValidStoreSchedule
public import TrailingOriginalGenericSerialPrefixAndCut
public import TrailingOriginalStandardFairGenericSerialMeasurability

@[expose] public section

namespace TwoTapes.TrailingInput

open scoped ENNReal
open TwoTapes.StagedDecoder MeasureTheory

/-- Add one genuine valid push tuple. Earlier commands are unchanged;
no extra command is consulted before the earlier T-th report. -/
def originalTrailingExtendStoreSchedule {κ : Nat}
    (source : CommandSchedule (StoreTuple κ)) (T : Nat) : CommandSchedule (StoreTuple κ) :=
  fun n => if n = T then some (fun _ => StoreOp.push false) else source n

private theorem original_trailing_stack_prefix_eq {κ : Nat}
    (left right : CommandSchedule (StoreTuple κ)) (T : Nat)
    (same : ∀ n, n < T → left n = right n) (i : Fin κ) (n : Nat) (inside : n ≤ T) :
    originalTrailingStoreStackAt left i n = originalTrailingStoreStackAt right i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have lt : n < T := Nat.lt_of_succ_le inside
      simp only [originalTrailingStoreStackAt, same n lt, ih (Nat.le_of_lt lt)]

theorem original_trailing_extended_schedule_prefix {κ : Nat}
    (source : CommandSchedule (StoreTuple κ)) (T : Nat) :
    ∀ n, n < T → originalTrailingExtendStoreSchedule source T n = source n := by
  intro n inside
  simp only [originalTrailingExtendStoreSchedule, ite_eq_right (Nat.ne_of_lt inside)]

theorem original_trailing_extended_schedule_valid {κ : Nat}
    (source : CommandSchedule (StoreTuple κ)) (T : Nat)
    (valid : OriginalTrailingValidStoreSchedule source T) :
    OriginalTrailingValidStoreSchedule (originalTrailingExtendStoreSchedule source T) (T+1) := by
  let ext := originalTrailingExtendStoreSchedule source T
  have same : ∀ n, n < T → ext n = source n :=
    original_trailing_extended_schedule_prefix source T
  refine ⟨?_,?_,?_⟩
  · intro n inside
    by_cases atT : n = T
    · simp [originalTrailingExtendStoreSchedule, atT]
    · have before : n < T := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ inside) atT
      change (ext n).isSome=true
      rw [same n before]
      exact valid.1 n before
  · intro n outside
    have later : T < n := Nat.lt_of_succ_le outside
    change originalTrailingExtendStoreSchedule source T n = none
    rw [originalTrailingExtendStoreSchedule, ite_eq_right (Nat.ne_of_gt later)]
    exact valid.2.1 n (Nat.le_of_lt later)
  · intro n cmd inside actual i reads
    by_cases atT : n = T
    · have command : cmd = fun _ => StoreOp.push false := Option.some.inj
        (actual.symm.trans (by simp [originalTrailingExtendStoreSchedule, atT]))
      rw [command] at reads
      rcases reads with pop | test
      · cases pop
      · cases test
    · have before : n < T := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ inside) atT
      change ext n = some cmd at actual
      rw [same n before] at actual
      change originalTrailingStoreStackAt ext i n ≠ []
      rw [original_trailing_stack_prefix_eq ext source T same i n (Nat.le_of_lt before)]
      exact valid.2.2 n cmd before actual i reads

/-- Actual longer-run work dominates the original shorter cut, on the
same stream and state. The appended command cannot shorten it. -/
theorem original_trailing_extended_schedule_work_le
    {p κ : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool))
    (source : CommandSchedule (StoreTuple κ)) (T : Nat)
    (s : TrailingState p Q Sym (StoreTuple κ))
    (start : s.work.header.ordinal ≤ T) (x : Nat → Bool) :
    originalTrailingExtendedSerialWork M source T 0 s x ≤
      originalTrailingExtendedSerialWork M (originalTrailingExtendStoreSchedule source T)
        (T+1) 0 s x := by
  classical
  let ext := originalTrailingExtendStoreSchedule source T
  have same : ∀ n, n < T → ext n = source n :=
    original_trailing_extended_schedule_prefix source T
  change originalTrailingExtendedSerialWork M source T 0 s x ≤
    originalTrailingExtendedSerialWork M ext (T+1) 0 s x
  by_cases done : ∃ k, runTrailingSerialToReply M ext x (T+1) k 0 s ≠ none
  · have late := Nat.find_spec done
    have earlyExt := original_trailing_serial_cut_success_mono M ext x T (T+1)
      (Nat.find done) 0 s start (Nat.le_succ T) late
    have prefixEq := original_trailing_serial_input_prefix_eq M ext source x T
      (Nat.find done) 0 s same
    have early : runTrailingSerialToReply M source x T (Nat.find done) 0 s ≠ none := by
      rw [← prefixEq]
      exact earlyExt
    have exist : ∃ k, runTrailingSerialToReply M source x T k 0 s ≠ none := ⟨_,early⟩
    have leftEq : originalTrailingExtendedSerialWork M source T 0 s x =
        (Nat.find exist : ℝ≥0∞) := by
      unfold originalTrailingExtendedSerialWork
      exact dite_eq_left exist
    have rightEq : originalTrailingExtendedSerialWork M ext (T+1) 0 s x =
        (Nat.find done : ℝ≥0∞) := by
      unfold originalTrailingExtendedSerialWork
      exact dite_eq_left done
    rw [leftEq,rightEq]
    exact Nat.cast_le.mpr (Nat.find_min' exist early)
  · have rightEq : originalTrailingExtendedSerialWork M ext (T+1) 0 s x = ⊤ := by
      unfold originalTrailingExtendedSerialWork
      exact dite_eq_right done
    rw [rightEq]
    exact le_top

end TwoTapes.TrailingInput
