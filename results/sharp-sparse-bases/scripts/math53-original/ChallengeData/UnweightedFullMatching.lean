module
public import ChallengeData.UnweightedComponentBound

@[expose] public section

namespace SharpSparseBases

universe u

variable {A : Type u} {d b k : ℕ} [DecidableEq A]

variable (w₁ w₂ : UnweightedWitness A d b k)

abbrev TestLeft (w : UnweightedWitness A d b k) := {a // a∈w.1.val}

noncomputable def fullPairMatching (C : Finset (PairTest w₁ w₂)) :
    Finset (TestLeft w₁ × TestLeft w₂) :=
  by classical exact Finset.univ.filter (fun p =>
    Sum.inl p.1∈C ∧ Sum.inr p.2∈C ∧ FullTestPair w₁ w₂ (.inl p.1) (.inr p.2))

end SharpSparseBases

