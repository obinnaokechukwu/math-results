module

public import TrailingSerialAbsoluteWindowHorizon

@[expose] public section

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder

/-- One report record per physical step, including steps without a reply.
The original runner first reaches the cut at the length of this same list. -/
theorem trailing_serial_completion_exact_cost
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (x : Nat → Bool) (cut K offset : Nat) (s : TrailingState p Q Sym Cmd)
    (out : TrailingState p Q Sym Cmd × List (TrailingReport p Cmd Reply))
    (seen : runTrailingSerialToReply M source x cut K offset s = some out) :
    out.2.length ≤ K ∧
      runTrailingSerialToReply M source x cut out.2.length offset s = some out := by
  induction K generalizing offset s out with
  | zero =>
    by_cases hit : s.work.header.ordinal = cut
    · have he : (s, []) = out := by
        simpa only [runTrailingSerialToReply, ite_eq_left hit, Option.some.injEq] using seen
      rw [← he]
      exact ⟨Nat.le_refl 0, by
        change runTrailingSerialToReply M source x cut 0 offset s = some (s, [])
        rw [runTrailingSerialToReply.eq_def]
        change (if s.work.header.ordinal = cut then some (s, []) else none) = some (s, [])
        rw [ite_eq_left hit]⟩
    · simp [runTrailingSerialToReply, hit] at seen
  | succ k ih =>
    by_cases hit : s.work.header.ordinal = cut
    · have he : (s, []) = out := by
        simpa only [runTrailingSerialToReply, ite_eq_left hit, Option.some.injEq] using seen
      rw [← he]
      exact ⟨Nat.zero_le _, by
        change runTrailingSerialToReply M source x cut 0 offset s = some (s, [])
        rw [runTrailingSerialToReply.eq_def]
        change (if s.work.header.ordinal = cut then some (s, []) else none) = some (s, [])
        rw [ite_eq_left hit]⟩
    · by_cases below : s.work.header.ordinal < cut
      · let ask := trailingAttemptsCoin M source s
        let next := if ask then offset + 1 else offset
        have unroll (fuel : Nat) :
            runTrailingSerialToReply M source x cut (fuel+1) offset s =
              (match trailingStep M source (fun _ _ => if ask then x offset else false) s with
              | none => none
              | some (u, report) =>
                  (runTrailingSerialToReply M source x cut fuel next u).map
                    (fun (finish, rs) => (finish, report :: rs))) := by
          rw [runTrailingSerialToReply, ite_eq_right hit, ite_eq_left below] <;> rfl
        rw [unroll k] at seen
        revert seen
        cases step : trailingStep M source (fun _ _ => if ask then x offset else false) s with
        | none =>
          intro seen
          cases seen
        | some pair =>
          rcases pair with ⟨u, report⟩
          let prepend (z : TrailingState p Q Sym Cmd × List (TrailingReport p Cmd Reply)) :=
            (z.1, report :: z.2)
          intro seen
          change (runTrailingSerialToReply M source x cut k next u).map prepend = some out at seen
          cases recRun : runTrailingSerialToReply M source x cut k next u with
          | none =>
            rw [recRun] at seen
            cases seen
          | some tail =>
            rcases tail with ⟨finish, rs⟩
            rw [recRun] at seen
            have he : (finish, report :: rs) = out := Option.some.inj seen
            obtain ⟨hLen, hAt⟩ := ih next u (finish, rs) recRun
            change runTrailingSerialToReply M source x cut rs.length next u =
              some (finish, rs) at hAt
            subst out
            constructor
            · exact Nat.succ_le_succ hLen
            · change runTrailingSerialToReply M source x cut (rs.length+1) offset s =
                some (finish, report :: rs)
              rw [unroll rs.length, step]
              change (runTrailingSerialToReply M source x cut rs.length next u).map prepend =
                some (finish, report :: rs)
              rw [hAt]
              rfl
      · simp [runTrailingSerialToReply, hit, below] at seen

/-- Count the literal original timeouts at cutoffs zero through K−1. -/
def trailingSerialTimeoutCount
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (x : Nat → Bool) (cut offset : Nat) (s : TrailingState p Q Sym Cmd) : Nat → Nat
  | 0 => 0
  | k+1 => trailingSerialTimeoutCount M source x cut offset s k +
      (if (runTrailingSerialToReply M source x cut k offset s).isNone then 1 else 0)

/-- Discrete tail-charge identity at the actual observation horizon. -/
theorem trailing_serial_timeout_count_eq_charge
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (x : Nat → Bool) (cut K offset : Nat) (s : TrailingState p Q Sym Cmd) :
    trailingSerialTimeoutCount M source x cut offset s K =
      (match runTrailingSerialToReply M source x cut K offset s with
        | none => K
        | some out => out.2.length) := by
  have persistTo (k l : Nat) (out : TrailingState p Q Sym Cmd × List (TrailingReport p Cmd Reply))
      (hkl : k ≤ l) (h : runTrailingSerialToReply M source x cut k offset s = some out) :
      runTrailingSerialToReply M source x cut l offset s = some out :=
    trailing_serial_fixed_cut_absolute_window_completion M source x x cut k l offset s out hkl
      (fun _ _ _ => rfl) h
  induction K with
  | zero =>
    cases h : runTrailingSerialToReply M source x cut 0 offset s with
    | none => rfl
    | some out =>
      have hbound := (trailing_serial_completion_exact_cost M source x cut 0 offset s out h).1
      exact (Nat.eq_zero_of_le_zero hbound).symm
  | succ k ih =>
    rw [trailingSerialTimeoutCount, ih]
    cases h : runTrailingSerialToReply M source x cut k offset s with
    | some out =>
      have later := persistTo k (k+1) out (Nat.le_succ _) h
      rw [later] <;> rfl
    | none =>
      cases later : runTrailingSerialToReply M source x cut (k+1) offset s with
      | none => rfl
      | some out =>
        obtain ⟨hbound, hexact⟩ :=
          trailing_serial_completion_exact_cost M source x cut (k+1) offset s out later
        have notEarlier : ¬ out.2.length ≤ k := by
          intro tooEarly
          have yes := persistTo out.2.length k out tooEarly hexact
          rw [h] at yes
          cases yes
        exact (show out.2.length = k+1 by omega).symm

end TwoTapes.TrailingInput
