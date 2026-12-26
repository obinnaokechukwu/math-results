module
public import ChallengeData.UnweightedFullPair
public import ChallengeData.WitnessEdgeCount

@[expose] public section

namespace SharpSparseBases

universe u

variable {A : Type u} {d b k : ℕ} [DecidableEq A]

variable (w₁ w₂ : UnweightedWitness A d b k)

def ClosedPairComponent (C : Finset (PairTest w₁ w₂)) : Prop :=
  ∀ t∈C,pairTestSlots w₁ w₂ t ⊆ sharedSlots (pairTestSlots w₁ w₂) C

theorem closed_nonfull_edges_ge (C : Finset (PairTest w₁ w₂)) (hC : ClosedPairComponent w₁ w₂ C)
    (hnonempty : C.Nonempty) (hnofull : ∀ t∈C,∀ q∈C,t≠q→¬FullTestPair w₁ w₂ t q) :
    2*(d+1) ≤ (sharedSlots (pairTestSlots w₁ w₂) C).card := by
  sorry

end SharpSparseBases

