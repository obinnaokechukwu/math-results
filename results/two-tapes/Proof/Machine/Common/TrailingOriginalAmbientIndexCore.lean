module

public import TrailingObservedAbsoluteReply

@[expose] public section

namespace TwoTapes.ReplyCutResource

def sumFin {n : Nat} (f : Fin n → Nat) : Nat := (List.ofFn f).sum

noncomputable def indexEventCount {samples : Nat} (P : Fin samples → Prop) : Nat :=
  sumFin (fun x => @ite Nat (P x) (Classical.propDecidable (P x)) 1 0)

end TwoTapes.ReplyCutResource

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- The finite designated-reply probe returns only a real emission at
the named original old ordinal, and does not report correctness when
the finite tick budget has failed to observe that emission. -/
def trailingDesignatedObservedReply
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (coins : CoinTable) (ordinal fuel : Nat) (initial : TrailingState p Q Sym Cmd) : Option Reply :=
  (runTrailingToReply M source coins (ordinal + 1) fuel initial).bind
    (fun result => trailingAbsoluteReplyAt result.2 ordinal)

/-- Censored wrongness is a real wrong emitted whole tuple, not a
guessed answer on a probe which has not reached its designated reply. -/
def trailingDesignatedProbeWrong {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (coins : CoinTable) (ordinal fuel : Nat) (initial : TrailingState p Q Sym Cmd)
    (truth : Reply) : Prop :=
  ∃ answer, trailingDesignatedObservedReply M source coins ordinal fuel initial = some answer ∧
    answer ≠ truth

/-- The finite censored cost is the actual number of preceding physical
work transitions when the named last reply is emitted, or the entire
bound when no successful observation exists. No fake output is filled
in at a timeout. -/
def trailingCappedMeasuredCost {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (cut K : Nat) (start : TrailingState p Q Sym Cmd) : Nat :=
  match runTrailingToReply M source coins cut K start with
  | none => K
  | some (_,rows) => rows.length

end TwoTapes.TrailingInput
