module
public import ChallengeData.UnweightedDiagonalFixed
public import ChallengeData.UnweightedDiagonalLabels
public import ChallengeData.UnweightedMomentAssembly
import all ChallengeData.UnweightedWitness
import all ChallengeData.WitnessProbability
import all ChallengeData.WitnessGreedy

@[expose] public section

namespace SharpSparseBases

open WeightedMarked

universe u

variable {A X Last : Type u} [Fintype A] [DecidableEq A]

variable {d b k : ℕ} {Z : Fin d→Type u}

variable [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] [Fintype Last] [Nonempty Last] [DecidableEq Last]

theorem unweighted_diagonal_bound (T : SolvedTable X A Z Last) (x : X) (a : A)
    (hk:0<k) (hkb:k≤b) (Q:ℝ) (hQ:1≤Q)
    (hsize : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q/(Fintype.card Last:ℝ)) :
    uniformMean (fun s : UnweightedSample Z Last b => (rowMarkedCount (k:=k) T x a s)^2) ≤
      rowWitnessMean A Last d b k * overlapLoss d b k (Fintype.card Last) Q *
      min (Real.exp ((k:ℝ)*(Fintype.card A:ℝ)*((b:ℝ)^(d+1)/(Fintype.card Last:ℝ))))
      (Real.exp (2*Real.sqrt ((k:ℝ)*(Fintype.card A:ℝ)*((b:ℝ)^(d+1)/(Fintype.card Last:ℝ))))) := by
  sorry

end SharpSparseBases

