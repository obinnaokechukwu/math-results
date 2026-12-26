module
public import ChallengeData.UnweightedWitness
public import ChallengeData.UnweightedOverlap
import all ChallengeData.WitnessProbability
import all ChallengeData.WitnessGreedy

@[expose] public section

namespace SharpSparseBases

open Real

universe u

variable {X A Y : Type u} {d b k : ℕ} {Z : Fin d→Type u}

variable [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]

variable [Fintype (Tuple Z)] [Nonempty (Tuple Z)]

noncomputable def markedLeftOverlap (T : SolvedTable X A Z Y) (x y : X) (a : A) : ℝ :=
  ∑ c∈Finset.univ.erase a, overlapG T x y a c

noncomputable def markedRightOverlap (T : SolvedTable X A Z Y) (x y : X) (a : A) : ℝ :=
  ∑ c∈Finset.univ.erase a, overlapG T x y c a

variable [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] [Fintype Y] [Nonempty Y] [DecidableEq Y]

noncomputable def rowWitnessMean (A Y : Type u) [Fintype A] [Fintype Y]
    (d b k : ℕ) : ℝ :=
  ((Fintype.card A-1).choose (k-1):ℝ)*(b.descFactorial k:ℝ)^(d+1)/(Fintype.card Y:ℝ)^k

end SharpSparseBases

