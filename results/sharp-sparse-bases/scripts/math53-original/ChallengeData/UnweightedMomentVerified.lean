module
public import ChallengeData.UnweightedOrdinaryPair
public import ChallengeData.UnweightedDiagonal

@[expose] public section

namespace SharpSparseBases

open Real

universe u

variable {X A Y : Type u} {d b k : ℕ} {Z : Fin d→Type u}
  [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [DecidableEq A]
  [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] [Fintype Y] [DecidableEq Y] [Nonempty Y]

theorem markedSecondMoment_verified (T : SolvedTable X A Z Y) (a : A)
    (hk : 0<k) (hkb : k≤b) (hkr : k≤Fintype.card A) (hr : 2≤Fintype.card A)
    (Q H : ℝ) (S : ℕ) (hQ : 1≤Q)
    (hsize : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q/(Fintype.card Y:ℝ))
    (hbad : ∀ x, ((Finset.univ.filter fun y : X=>y≠x ∧ H<overlapTotal T x y).card)<S) :
    let τ := (Fintype.card Y:ℝ)/((b-k+1:ℕ):ℝ)^(d+1)
    let θ := ((k-1:ℕ):ℝ)/((Fintype.card A-1:ℕ):ℝ)
    let D := overlapLoss d b k (Fintype.card Y) Q
    let M := min (exp ((k:ℝ)*(Fintype.card A:ℝ)*((b:ℝ)^(d+1)/(Fintype.card Y:ℝ))))
      (exp (2*sqrt ((k:ℝ)*(Fintype.card A:ℝ)*((b:ℝ)^(d+1)/(Fintype.card Y:ℝ)))))
    let μ := (Fintype.card X:ℝ)*rowWitnessMean A Y d b k
    uniformMean (fun t : UnweightedSample Z Y b => (totalMarkedCount (k:=k) T a t)^2)≤
      D*(exp (τ*θ^2*H)*(1+(Fintype.card A:ℝ)/(Fintype.card X:ℝ)*(2*τ*θ+τ^2*θ^2))+
        ((S:ℝ)+1)*M/μ)*μ^2 := by
  sorry

end SharpSparseBases

