module
public import ChallengeData.Tables
public import ChallengeData.WitnessMatching
public import ChallengeData.WitnessProbability
import all ChallengeData.WitnessGreedy
import all ChallengeData.WitnessProbability

@[expose] public section

namespace SharpSparseBases

universe u

variable {X A Last : Type u} {d b k : ℕ} {Z : Fin d → Type u}

abbrev UnweightedSample (Z : Fin d → Type u) (Last : Type u) (b : ℕ) :=
  (∀ i, Fin b → Z i) × (Fin b → Last)

abbrev UnweightedWitness (A : Type u) (d b k : ℕ) :=
  Σ S : {S : Finset A // S.card = k}, Fin (d+1) → ({a // a ∈ S.val} ↪ Fin b)

def witnessSuccess (T : SolvedTable X A Z Last) (x : X)
    (w : UnweightedWitness A d b k) (sample : UnweightedSample Z Last b) : Prop :=
  ∀ a : {a // a ∈ w.1.val},
    sample.2 (w.2 (Fin.last d) a) =
      T.F x a.val (fun i => sample.1 i (w.2 i.castSucc a))

abbrev MarkedWitness (A : Type u) [DecidableEq A] (a : A) (d b k : ℕ) :=
  Σ S : {S : Finset A // S.card = k ∧ a ∈ S}, Fin (d+1) → ({c // c ∈ S.val} ↪ Fin b)

def forgetMark [DecidableEq A] {a : A} (w : MarkedWitness A a d b k) :
    UnweightedWitness A d b k :=
  ⟨⟨w.1.val,w.1.property.1⟩,w.2⟩

noncomputable def rowMarkedCount [Fintype A] [DecidableEq A]
    (T : SolvedTable X A Z Last) (x : X) (a : A) (sample : UnweightedSample Z Last b) : ℝ :=
  by classical exact ∑ w : MarkedWitness A a d b k, if witnessSuccess T x (forgetMark w) sample then 1 else 0

noncomputable def totalMarkedCount [Fintype X] [Fintype A] [DecidableEq A]
    (T : SolvedTable X A Z Last) (a : A) (sample : UnweightedSample Z Last b) : ℝ :=
  ∑ x, rowMarkedCount (k:=k) T x a sample

end SharpSparseBases

