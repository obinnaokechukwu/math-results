module
public import ChallengeData.FiniteFiftyParameters
public import ChallengeData.UnweightedPivot
public import ChallengeData.UnweightedWitness
import all ChallengeData.WitnessGreedy

@[expose] public section

namespace SharpSparseBases

namespace FiniteFifty

open Real

universe u

variable {X A Y : Type u} [Fintype A] [Fintype X] [Fintype Y]
  [DecidableEq A] [DecidableEq X] [DecidableEq Y]

end FiniteFifty

end SharpSparseBases

