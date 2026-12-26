module
public import ChallengeData.FiniteFiftyMomentBridge
public import ChallengeData.UnweightedOrdinaryPair
public import ChallengeData.UnweightedDiagonal

@[expose] public section

namespace SharpSparseBases

namespace FiniteFifty

open Real

open scoped Pointwise

universe u

variable {X A Y : Type u} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype A] [DecidableEq A]

theorem latin_finite_fifty_verified {G A : Type u} [Fintype G] [Fintype A]
    [DecidableEq G] [DecidableEq A] [Nonempty G]
    (T : LatinTable (fun _ : Fin 2 => G) A) (hN : 3≤Fintype.card G)
    (S : Finset A) (hS : (S.card:ℝ)≤sqrt (Fintype.card G)) :
    ∃ B : Box (fun _ : Fin 2 => G), Covers T.map B S ∧
      (unitCost B:ℝ)≤50*sqrt (Fintype.card G)*log (log (Fintype.card G))/log (Fintype.card G) := by
  sorry

theorem group_finite_fifty_verified {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (hN : 3≤Fintype.card G) (S : Finset G) (hS : (S.card:ℝ)≤sqrt (Fintype.card G)) :
    ∃ B : Finset G, S⊆B^2 ∧
      (B.card:ℝ)≤50*sqrt (Fintype.card G)*log (log (Fintype.card G))/log (Fintype.card G) := by
  sorry

end FiniteFifty

end SharpSparseBases

