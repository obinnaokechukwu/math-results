module
public import ChallengeData.UnweightedFullMatching
import all ChallengeData.WitnessProbability
import all ChallengeData.WitnessGreedy

@[expose] public section

namespace SharpSparseBases

universe u

variable {X A Last : Type u} {d b k : ℕ} {Z : Fin d→Type u} [DecidableEq A]

variable [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] [Fintype Last] [Nonempty Last] [DecidableEq Last]

variable (w₁ w₂ : UnweightedWitness A d b k)

variable (T : SolvedTable X A Z Last) (x y : X)

noncomputable def pairFullWeight (p : TestLeft w₁ × TestLeft w₂) : ℝ :=
  (Fintype.card Last:ℝ)*overlapG T x y p.1.val p.2.val

theorem joint_witness_component_bound (Q : ℝ) (hQ : 1≤Q)
    (hsize : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q/(Fintype.card Last:ℝ)) :
    (d+1)*(fullPairMatching w₁ w₂ Finset.univ).card ≤
        (sharedSlots (pairTestSlots w₁ w₂) Finset.univ).card ∧
    uniformProb (fun s => witnessSuccess T x w₁ s ∧ witnessSuccess T y w₂ s) *
      (Fintype.card Last:ℝ)^(2*k) ≤
      (Q^2*(Fintype.card Last:ℝ)^(1/(2*((d+1):ℝ))))^
        ((sharedSlots (pairTestSlots w₁ w₂) Finset.univ).card-(d+1)*(fullPairMatching w₁ w₂ Finset.univ).card) *
        ∏ p∈fullPairMatching w₁ w₂ Finset.univ,pairFullWeight w₁ w₂ T x y p := by
  sorry

end SharpSparseBases

