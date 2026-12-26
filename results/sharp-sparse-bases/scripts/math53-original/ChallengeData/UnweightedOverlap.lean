module
public import ChallengeData.Tables
public import ChallengeData.WitnessProbability
import all ChallengeData.WitnessGreedy
import all ChallengeData.WitnessProbability

@[expose] public section

namespace SharpSparseBases

universe u

variable {X A Last : Type u} {d : ℕ} {Z : Fin d → Type u}

noncomputable def overlapG [Fintype (Tuple Z)] (T : SolvedTable X A Z Last)
    (x y : X) (a c : A) : ℝ :=
  uniformProb fun z => T.F x a z = T.F y c z

noncomputable def overlapTotal [Fintype A] [Fintype (Tuple Z)] (T : SolvedTable X A Z Last)
    (x y : X) : ℝ := ∑ a, ∑ c, overlapG T x y a c

def rowOutputs [Fintype A] [DecidableEq Last] (T : SolvedTable X A Z Last)
    (x : X) (z : Tuple Z) : Finset Last := Finset.univ.image (fun a => T.F x a z)

end SharpSparseBases

