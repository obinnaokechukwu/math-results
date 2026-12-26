module

public import AdaptiveCoinTreeCore
public import TrailingAttemptGate

@[expose] public section

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder
open TwoTapes.AdaptiveCoin

def mapAttemptTree (f : X → Y) : Tree Addr X → Tree Addr Y
  | .leaf x => .leaf (f x)
  | .query a l h => .query a (mapAttemptTree f l) (mapAttemptTree f h)

theorem replay_mapAttemptTree (f : X → Y) (read : Nat → Addr → Bool)
    (i : Nat) (t : Tree Addr X) :
    replay read i (mapAttemptTree f t) =
      ((replay read i t).1, f (replay read i t).2) := by
  induction t generalizing i with
  | leaf x => rfl
  | query a l h ihL ihH =>
      cases hb : read i a <;> simp [mapAttemptTree, replay, hb, ihL, ihH]

abbrev AttemptOutcome (p : Nat) (Q Cmd Sym Reply : Type) :=
  Option (TrailingState p Q Sym Cmd × List (TrailingReport p Cmd Reply))

/-- Exact original cutoff runner turned into a decision tree. A coin-first
failing consult is a query; that branch is a leaf labelled `none`. -/
def trailingAttemptTree {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (cut : Nat) :
    Nat → TrailingState p Q Sym Cmd → Tree (Nat × Nat) (AttemptOutcome p Q Cmd Sym Reply)
  | 0, s => .leaf (if s.work.header.ordinal = cut then some (s, []) else none)
  | k+1, s =>
      if s.work.header.ordinal = cut then .leaf (some (s, []))
      else if s.work.header.ordinal < cut then
        let go := fun b =>
          match trailingStep M source (fun _ _ => b) s with
          | none => .leaf none
          | some (u, report) =>
              mapAttemptTree (Option.map (fun (finish, rs) => (finish, report :: rs)))
                (trailingAttemptTree M source cut k u)
        if trailingAttemptsCoin M source s then
          .query (s.work.header.ordinal, s.work.header.nextCoin) (go false) (go true)
        else go false
      else .leaf none

private theorem mapAttemptOption_eq_bind (f : X → Y) (o : Option X) :
    o.map f = o.bind (fun x => some (f x)) := by
  cases o <;> rfl

theorem trailing_attempt_tree_table {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (cut : Nat)
    (coins : CoinTable) (fuel : Nat) (start : TrailingState p Q Sym Cmd) (i : Nat) :
    (replay (table (fun a : Nat × Nat => coins a.1 a.2)) i
      (trailingAttemptTree M source cut fuel start)).2 =
      runTrailingToReply M source coins cut fuel start := by
  induction fuel generalizing start i with
  | zero => rfl
  | succ k ih =>
      by_cases hit : start.work.header.ordinal = cut
      · simp [trailingAttemptTree, runTrailingToReply, hit, replay]
      · by_cases inside : start.work.header.ordinal < cut
        · have hs := trailing_step_eq_attempt_gate M source coins start
          by_cases ask : trailingAttemptsCoin M source start = true
          · simp only [ask, ite_true] at hs
            have main (b : Bool) (hb : coins start.work.header.ordinal start.work.header.nextCoin = b) :
                trailingStep M source coins start =
                  trailingStep M source (fun _ _ => b) start := by
              simpa only [hb] using hs
            cases hb : coins start.work.header.ordinal start.work.header.nextCoin <;>
              rw [runTrailingToReply, ite_eq_right hit, ite_eq_left inside, main _ hb] <;>
              simp only [trailingAttemptTree, ite_eq_right hit, ite_eq_left inside, ask, ite_true,
                replay, table, hb] <;>
              split <;> rename_i hStep <;>
                simp [replay, replay_mapAttemptTree, ih, hStep, mapAttemptOption_eq_bind] <;> rfl
          · have noAsk : trailingAttemptsCoin M source start = false := by
              cases h : trailingAttemptsCoin M source start <;> simp_all
            simp only [noAsk, Bool.false_eq_true, ite_false] at hs
            rw [runTrailingToReply, ite_eq_right hit, ite_eq_left inside, hs]
            simp only [trailingAttemptTree, ite_eq_right hit, ite_eq_left inside,
              noAsk, Bool.false_eq_true, ite_false]
            split <;> rename_i hStep <;>
                simp [replay, replay_mapAttemptTree, ih, hStep, mapAttemptOption_eq_bind] <;> rfl
        · simp [trailingAttemptTree, runTrailingToReply, hit, inside, replay]

end TwoTapes.TrailingInput
