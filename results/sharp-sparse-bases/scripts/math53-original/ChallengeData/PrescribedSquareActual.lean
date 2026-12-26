module
public import ChallengeData.PrescribedSquareExample
public import ChallengeData.IntegerCritical
public import ChallengeData.SparseFullUpperBridge

@[expose] public section

open Filter Topology Real

open scoped BigOperators

namespace SharpSparseBases

open WeightedAsymptotic

theorem prescribed_square_upper_uniform (a : ℝ) (ha : 1≤a) (N : ℕ→ℕ)
    (hNp : ∀ n,0<N n)
    (T : ∀ n,LatinTable (fun _ : Fin 2=>Fin (N n)) (Fin (N n)))
    (hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop) :
    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∀ S : Finset (Fin (N n)),
      S.card=criticalTargets 2 (N n) →
      ∃ B : Box (fun _ : Fin 2=>Fin (N n)),Covers (T n).map B S ∧
        (B 1).card≤squareColumnCap a (N n) ∧
        ((B 0).card:ℝ)≤(2*(1+a)+δ)*criticalIntegerScale (N n) := by
  sorry

end SharpSparseBases

