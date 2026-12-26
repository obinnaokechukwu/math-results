module
public import ChallengeData.UnweightedComponents
public import ChallengeData.WitnessIndependence
import all ChallengeData.WitnessGreedy
import all ChallengeData.WitnessProbability

@[expose] public section

namespace SharpSparseBases

universe u

variable {X A Last : Type u} {d b k : ℕ} {Z : Fin d→Type u}

variable (w₁ w₂ : UnweightedWitness A d b k)

def FullTestPair (t q : PairTest w₁ w₂) : Prop :=
  ∀ j,pairTestPosition w₁ w₂ t j=pairTestPosition w₁ w₂ q j

end SharpSparseBases

