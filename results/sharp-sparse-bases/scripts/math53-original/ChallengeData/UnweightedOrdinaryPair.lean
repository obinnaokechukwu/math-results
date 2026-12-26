module
public import ChallengeData.UnweightedMarkedMatching
public import ChallengeData.UnweightedInjectionAverage
import all ChallengeData.WitnessProbability
import all ChallengeData.WitnessGreedy

@[expose] public section

namespace SharpSparseBases

open Real

universe u

variable {X A Y : Type u} {d b k : ℕ} {Z : Fin d→Type u}
  [Fintype A] [DecidableEq A] [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)]
  [Fintype Y] [DecidableEq Y] [Nonempty Y]

theorem unweighted_ordinary_pair (T : SolvedTable X A Z Y)
    (x y : X) (hxy : x≠y) (a : A) (hk : 0<k) (hkb : k≤b)
    (hkr : k≤Fintype.card A) (hr : 2≤Fintype.card A)
    (Q H : ℝ) (hQ : 1≤Q)
    (hsize : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q/(Fintype.card Y:ℝ))
    (hH : overlapTotal T x y≤H) :
    let τ := (Fintype.card Y:ℝ)/((b-k+1:ℕ):ℝ)^(d+1)
    let θ := ((k-1:ℕ):ℝ)/((Fintype.card A-1:ℕ):ℝ)
    uniformMean (fun t : UnweightedSample Z Y b =>
      rowMarkedCount (k:=k) T x a t*rowMarkedCount (k:=k) T y a t) ≤
      (rowWitnessMean A Y d b k)^2*overlapLoss d b k (Fintype.card Y) Q*
        exp (τ*θ^2*H)*(1+τ*θ*markedLeftOverlap T x y a)*(1+τ*θ*markedRightOverlap T x y a) := by
  sorry

end SharpSparseBases

