module

public import StagedDecoderReplay
public import AdaptiveInitCubeMaskSemantics

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.AdaptiveCube

/-- The literal column-major selection on the same chronological word list. -/
def canonicalFairLiteralCoinTable (T : Nat) (ws : List (List Bool))
    (choice : Fin ws.length) : CoinTable :=
  fun i j => readAt (ws.get choice) (j * T + i)

end TwoTapes.TrailingInput
