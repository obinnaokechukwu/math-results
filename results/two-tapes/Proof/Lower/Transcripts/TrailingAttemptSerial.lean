module

public import TrailingAttemptTree

@[expose] public section

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder
open TwoTapes.AdaptiveCoin

/-- The paper's single chronological coin stream. Silent steps do not
consume a bit; recruited bits come from i, then from i+1, independently
of stage boundaries. A failed attempted transition terminates immediately. -/
def runTrailingSerialToReply {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (stream : Nat → Bool) (cut : Nat) :
    Nat → Nat → TrailingState p Q Sym Cmd → AttemptOutcome p Q Cmd Sym Reply
  | 0, _, s => if s.work.header.ordinal = cut then some (s, []) else none
  | k+1, i, s =>
      if s.work.header.ordinal = cut then some (s, [])
      else if s.work.header.ordinal < cut then
        let ask := trailingAttemptsCoin M source s
        let b := if ask then stream i else false
        match trailingStep M source (fun _ _ => b) s with
        | none => none
        | some (u, report) =>
            (runTrailingSerialToReply M source stream cut k
              (if ask then i+1 else i) u).map (fun (finish, rs) => (finish, report :: rs))
      else none

theorem trailing_attempt_tree_serial {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (stream : Nat → Bool) (cut fuel i : Nat) (s : TrailingState p Q Sym Cmd) :
    (replay (serial stream) i (trailingAttemptTree M source cut fuel s)).2 =
      runTrailingSerialToReply M source stream cut fuel i s := by
  induction fuel generalizing i s with
  | zero => rfl
  | succ k ih =>
      by_cases hit : s.work.header.ordinal = cut
      · simp [trailingAttemptTree, runTrailingSerialToReply, hit, replay]
      · by_cases inside : s.work.header.ordinal < cut
        · cases ha : trailingAttemptsCoin M source s
          · simp only [trailingAttemptTree, runTrailingSerialToReply, ite_eq_right hit, ite_eq_left inside,
              ha, Bool.false_eq_true, ite_false]
            cases hStep : trailingStep M source (fun _ _ => false) s <;>
              simp [replay, replay_mapAttemptTree, ih]
          · cases hb : stream i
            · simp only [trailingAttemptTree, runTrailingSerialToReply, ite_eq_right hit, ite_eq_left inside,
                ha, ite_true, replay, serial, hb]
              cases hStep : trailingStep M source (fun _ _ => false) s <;>
                simp [replay, replay_mapAttemptTree, ih]
            · simp only [trailingAttemptTree, runTrailingSerialToReply, ite_eq_right hit, ite_eq_left inside,
                ha, ite_true, replay, serial, hb]
              cases hStep : trailingStep M source (fun _ _ => true) s <;>
                simp [replay, replay_mapAttemptTree, ih]
        · simp [trailingAttemptTree, runTrailingSerialToReply, hit, inside, replay]

end TwoTapes.TrailingInput
