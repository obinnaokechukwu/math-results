module

public import TrailingAttemptTree
public import TrailingObservedAbsoluteReply

@[expose] public section

namespace TwoTapes.TrailingInput

noncomputable def originalEarlyWrongBit {p : Nat} {Q Cmd Sym Reply : Type}
    (stage : Nat) (truth : Reply) (o : AttemptOutcome p Q Cmd Sym Reply) : Bool := by
  classical
  exact decide (∃ answer, o.bind (fun result => trailingAbsoluteReplyAt result.2 stage) =
    some answer ∧ answer ≠ truth)

end TwoTapes.TrailingInput
