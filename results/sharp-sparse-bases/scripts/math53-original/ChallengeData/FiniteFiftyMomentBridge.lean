module
public import ChallengeData.FiniteFiftyConclusions
public import ChallengeData.UnweightedMomentAssembly

@[expose] public section

namespace SharpSparseBases

namespace FiniteFifty

open Real

universe u

variable {X A Y : Type u} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype A] [DecidableEq A]

end FiniteFifty

end SharpSparseBases

