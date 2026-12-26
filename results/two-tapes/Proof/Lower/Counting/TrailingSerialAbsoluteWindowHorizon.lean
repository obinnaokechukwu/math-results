module

public import TrailingAttemptSerial

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- A bounded completion of this one original scheduled run and cut
depends only on the absolute chronological coin window it can read,
and survives a larger fuel bound with the same complete output. -/
theorem trailing_serial_fixed_cut_absolute_window_completion
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (x y : Nat → Bool) (cut K L offset : Nat) (s : TrailingState p Q Sym Cmd)
    (out : TrailingState p Q Sym Cmd × List (TrailingReport p Cmd Reply))
    (hKL : K ≤ L) (agree : ∀ j, offset ≤ j → j < offset+K → x j = y j)
    (seen : runTrailingSerialToReply M source x cut K offset s = some out) :
    runTrailingSerialToReply M source y cut L offset s = some out := by
  have hitResult (z : Nat → Bool) (fuel i : Nat) (u : TrailingState p Q Sym Cmd)
      (hit : u.work.header.ordinal = cut) :
      runTrailingSerialToReply M source z cut fuel i u = some (u, []) := by
    cases fuel <;> rw [runTrailingSerialToReply, ite_eq_left hit]
  induction K generalizing L offset s out with
  | zero =>
      by_cases hit : s.work.header.ordinal = cut
      · exact (hitResult y L offset s hit).trans ((hitResult x 0 offset s hit).symm.trans seen)
      · simp [runTrailingSerialToReply, hit] at seen
  | succ k ih =>
      cases L with
      | zero => omega
      | succ l =>
          by_cases hit : s.work.header.ordinal = cut
          · exact (hitResult y (l+1) offset s hit).trans
              ((hitResult x (k+1) offset s hit).symm.trans seen)
          · by_cases below : s.work.header.ordinal < cut
            · let ask : Bool := trailingAttemptsCoin M source s
              let iNext : Nat := if ask then offset + 1 else offset
              let prepend (report : TrailingReport p Cmd Reply) :
                  (TrailingState p Q Sym Cmd × List (TrailingReport p Cmd Reply)) →
                    (TrailingState p Q Sym Cmd × List (TrailingReport p Cmd Reply)) :=
                fun (finish, rs) => (finish, report :: rs)
              have unroll (z : Nat → Bool) (fuel : Nat) :
                  runTrailingSerialToReply M source z cut (fuel+1) offset s =
                    (match trailingStep M source (fun _ _ => if ask then z offset else false) s with
                    | none => none
                    | some (u, report) =>
                        (runTrailingSerialToReply M source z cut fuel iNext u).map
                          (prepend report)) := by
                rw [runTrailingSerialToReply, ite_eq_right hit, ite_eq_left below] <;> rfl
              have sameBit : (if ask then x offset else false) =
                  (if ask then y offset else false) :=
                congrArg (fun bit : Bool => if ask then bit else false)
                  (agree offset (Nat.le_refl _) (by omega))
              have seenStep := (unroll x k).symm.trans seen
              rw [unroll y l, ← sameBit]
              generalize trailingStep M source (fun _ _ => if ask then x offset else false) s =
                actualStep at seenStep ⊢
              cases actualStep with
              | none =>
                  change (none : AttemptOutcome p Q Cmd Sym Reply) = some out at seenStep
                  cases seenStep
              | some nextReport =>
                  rcases nextReport with ⟨u, report⟩
                  have lo : offset ≤ iNext := by
                    change offset ≤ (if ask then offset + 1 else offset)
                    split <;> omega
                  have hi : iNext ≤ offset + 1 := by
                    change (if ask then offset + 1 else offset) ≤ offset + 1
                    split <;> omega
                  have tailAgree : ∀ j, iNext ≤ j → j < iNext + k → x j = y j := by
                    intro j left right
                    exact agree j (by omega) (by omega)
                  change (runTrailingSerialToReply M source x cut k iNext u).map
                    (prepend report) = some out at seenStep
                  change (runTrailingSerialToReply M source y cut l iNext u).map
                    (prepend report) = some out
                  revert seenStep
                  cases seenTail : runTrailingSerialToReply M source x cut k iNext u with
                  | none =>
                      intro bad
                      change (none : AttemptOutcome p Q Cmd Sym Reply) = some out at bad
                      cases bad
                  | some tail =>
                      intro good
                      have laterTail := ih l iNext u tail (Nat.le_of_succ_le_succ hKL)
                        tailAgree seenTail
                      rw [laterTail]
                      exact good
            · simp [runTrailingSerialToReply, hit, below] at seen

end TwoTapes.TrailingInput
