module

public import TrailingSerialAbsoluteWindowHorizon
public import TrailingObservedAbsoluteReply

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- The original chronological first cut at the designated old reply ordinal.
Only the genuine reply selector from the reached reports is returned. -/
def trailingSerialLiteralAbsoluteReplyAtCap
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (stream : Nat → Bool) (d K : Nat) (start : TrailingState p Q Sym Cmd) : Option Reply :=
  (runTrailingSerialToReply M source stream (d+1) K 0 start).bind
    (fun out => trailingAbsoluteReplyAt out.2 d)

/-- The emitted whole reply survives longer fuel and changes to unobserved
chronological bits of the very same original input. -/
theorem trailing_serial_literal_absolute_reply_window
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (x y : Nat → Bool) (d K L : Nat) (start : TrailingState p Q Sym Cmd)
    (hKL : K ≤ L) (agree : ∀ j, j < K → x j = y j)
    {reply : Reply}
    (seen : trailingSerialLiteralAbsoluteReplyAtCap M source x d K start = some reply) :
    trailingSerialLiteralAbsoluteReplyAtCap M source y d L start = some reply := by
  unfold trailingSerialLiteralAbsoluteReplyAtCap at seen ⊢
  obtain ⟨out, ran, selected⟩ := Option.bind_eq_some_iff.mp seen
  have again := trailing_serial_fixed_cut_absolute_window_completion M source x y
    (d+1) K L 0 start out hKL (by
      intro j _ under
      exact agree j (by simpa only [Nat.zero_add] using under)) ran
  exact Option.bind_eq_some_iff.mpr ⟨out, again, selected⟩

/-- A bounded designated observation is a literal depth-`K` event.
This equates missing replies as well, but only at equal fuel. -/
theorem trailing_serial_literal_absolute_reply_prefix
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (x y : Nat → Bool) (d K : Nat) (start : TrailingState p Q Sym Cmd)
    (agree : ∀ j, j < K → x j = y j) :
    trailingSerialLiteralAbsoluteReplyAtCap M source x d K start =
      trailingSerialLiteralAbsoluteReplyAtCap M source y d K start := by
  apply Option.ext
  intro reply
  constructor
  · intro seen
    exact trailing_serial_literal_absolute_reply_window M source x y d K K start
      (Nat.le_refl K) agree seen
  · intro seen
    exact trailing_serial_literal_absolute_reply_window M source y x d K K start
      (Nat.le_refl K) (fun j hj => (agree j hj).symm) seen

end TwoTapes.TrailingInput
